"""Build the clocked reader, expose direct entry points, and run its ROM.
Run query.py or check_all.py with python -I -B. No nonstandard dependencies.
"""
from pathlib import Path
from math import comb
import hashlib
from types import SimpleNamespace
import machine as m
import ap

SOURCE=Path(__file__).with_name("rules.py").read_text(encoding="utf8")
def config(k=96,r=64,er=1000,u=40,both=False,sign=1,*,test=False,n=None,h=None,d=16):
    # Full-scale symbolic defaults. For executable reduced tests use bench().
    assert sign in (-1,1)
    assert k>=10 and 1<=r and 1<=er<=1000
    n=n or 1<<k
    assert n>=32 and n&(n-1)==0
    L=max(13,(r+32).bit_length()+2)
    key=3*L+14
    rec=key+268
    cat=rec*(4*d+1)**3*(1<<14)
    if h is None: h=cat+256
    if not test:
        assert k>=64 and n==1<<k and h>=cat+256 and er==1000 and d==16 and u>=30
        assert r>=12 and (r+32).bit_length()<k
    g=max(h+u,n)+8
    t=n*n
    B=t+n+h+u+16
    P=26*B+8
    C=161*B
    cmd=11+2*C
    head=18+cmd+64
    maxe=(2*er+1)**3*16384
    A=3*n+83
    start=3*(t+4)
    ax=2+P*(1+int(both))
    maxletter=1+max(3*(2*r+1)*ax,start+8*(A+head+maxe*rec))
    if not test:
        assert 1024*(maxletter+6*g+rec*16384*(2*r+1)**3+cat**2)<1<<(3*k)
        assert g<=2*n and n//20>128*k and n//4>132*k+m.FRAME+9
    return dict(N=n,T=t,H=h,U=u,G=g,L=L,MID=sum(1<<(j*L-1) for j in (1,2,3)),
                KEY=key,REC=rec,CAT=cat,D=d,ER=er,MAXE=maxe,R=r,SIDE=2*r+1,
                AX=ax,P=P,C=C,CMD=cmd,HEAD=head,A=A,START=start,BOTH=int(both),
                SIGN=1 if both else sign,DEN=1967**25,
                CATALAN=sum((comb(2*i,i)//(i+1))<<(20*i) for i in range(13)))

def bench(both=False,sign=1,**changes):
    p=dict(k=16,r=1,er=1,u=30,n=64,h=80,d=1,both=both,sign=sign,test=True)
    cat=changes.pop('cat',2048)
    p.update(changes)
    ans=config(**p)
    ans['CAT']=cat
    return ans

class Image:
    """Two runs of real ROM bytes. Gaps and trailing padding are zero."""
    def __init__(self,c,program):
        self.c=c
        self.first=c.image()
        self.second=b''.join(x.to_bytes(m.SLOT//8,'little') for x in program.code)
        self.end=m.CODE+8*len(self.second)
        self.sha=hashlib.sha256(self.first+len(self.first).to_bytes(8,'little')+
                                m.CODE.to_bytes(max(8,(m.CODE.bit_length()+7)//8),'little')+self.second).hexdigest()
        assert len(self.first)*8<=m.CODE and self.end<program.N
    def __and__(self,mask):
        if mask==0: return 0
        raise ValueError('unshifted image')
    def __rshift__(self,i):
        if i>=self.end: return 0
        if i>=m.CODE: buf=self.second; i-=m.CODE
        else: buf=self.first
        j=i>>3
        return int.from_bytes(buf[j:j+max(m.SLOT,self.c.B)//8+1],'little')>>(i&7)
    def instruction(self,i):
        return (self>>(m.CODE+(i<<(m.SLOT.bit_length()-1))))&((1<<m.SLOT)-1)

class Reader:
    def __init__(self,k=96,constants=None):
        self.k=k
        self.params=constants or config(k)
        self.c=m.cpu(k)
        self.compiler=m.Compiler(self.c,k,self.params,SOURCE).build()
        self.image=Image(self.c,self.compiler)
        self.outputs={}
        env=dict(self.params,store=self.outputs.__setitem__,raw=self.raw)
        exec(compile(SOURCE,'rules.py','exec'),env)
        self.r=SimpleNamespace(**env)
    def graph(self,visible=0):
        return m.Graph(self.c,self.k,self.image,visible)
    def raw(self,vis,a,b,axis):
        return m.raw_primitive(self.c,self.k,self.image,vis,a,b,axis,self.params["N"])
    def direct(self,index,word):
        self.outputs.clear()
        ok=self.r.verify(index+(word<<(3*self.r.G)))
        return ok,tuple(self.outputs.get(i,0) for i in range(2,9))
    def emulator(self):
        return Emulator(self)

class Emulator:
    """Reference execution of bytecode on representable instances.
    Keep signed intermediates as integers, not arrays of W high ones.
    ROM reads are lazy. The test bound is independent of graph size.
    """
    def __init__(self,reader):
        self.reader=reader
        self.program=reader.compiler
        self.rom=reader.image
        self.ins=[m.unpack(self.rom.instruction(i)) for i in range(len(self.program.code))]
        self.count=0
    def run(self,f,*args,limit=10000000):
        regs=[0]*self.program.regs
        if f=='boot':
            pc=0
            regs[0]=args[0]
            out=1
        else:
            pc=self.program.addr[f]
            params,r,z=self.program.calls[f]
            assert len(params)==len(args)
            for p,x in zip(params,args): regs[p.i]=x
            regs[r.i]=-1
            out=z.i
        W=self.program.N
        steps=0
        ins=self.ins
        while pc!=-1:
            code,d,a,b,y=ins[pc]
            steps+=1
            if steps>limit: raise RuntimeError((f,'step limit',pc))
            x,z=regs[a],regs[b]
            pc+=1
            if code==m.HALT: break
            elif code==m.MOV: v=x
            elif code==m.LIT: v=y
            elif code==m.ROM: v=self.rom
            elif code==m.ADD: v=x+z
            elif code==m.SUB: v=x-z
            elif code==m.AND: v=x&z
            elif code==m.OR: v=x|z
            elif code==m.XOR: v=x^z
            elif code==m.LEFT:
                s=z&(W-1)
                if x and s>1<<27: raise OverflowError(('large shift',pc-1,s))
                v=x<<s if x else 0
            elif code==m.RIGHT:
                s=z&(W-1)
                if isinstance(x, int) and x<0:
                    if W-s>1<<27: raise OverflowError(('negative logical shift',pc-1,s))
                    v=(x>>s)&((1<<(W-s))-1)
                else: v=x>>s
            elif code==m.EQ: v=int(x==z)
            elif code==m.LT: v=int(x<z)
            elif code==m.BZ:
                if not x: pc=y
                continue
            elif code==m.JMP: pc=y; continue
            elif code==m.RET: pc=x; continue
            else: raise ValueError(code)
            regs[d]=v
        self.regs=regs
        self.count+=steps
        self.steps=steps
        self.outputs=regs[2:9]
        return regs[out]

