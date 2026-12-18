"""Finite matching rule. Python 3.10+, standard library, assertions enabled.
All addresses are zero based. Little endian words. A transverse axis a=0
denotes a vertical line. Raw sites are d address words and a packed word.
See manifest() for field positions and build() for the self-describing ROM.
"""
import argparse
import json
from itertools import product
from hashlib import sha256

T,F=0,1
BOOL=3
V=512
ZERO, INPUT, SELF, LIT, INV, AND, ADD, SHL, SHR, CHECK, COPY=range(11)
OPS='zero input self literal not and add left right require copy'.split()
def select_frame(reduced=False):
    """Select before building any rules. Both frames have S = 3 modulo 4."""
    global SOLID,GAP,TRACKS,S
    SOLID,GAP,TRACKS=((48,9,(3,8,13,18,28,34,40)) if reduced else
                      (240,41,(24,56,88,104,152,184,216)))
    S=7*(SOLID+GAP)
    assert S%4==3 and GAP%2 and SOLID%2==0

select_frame()

def template(k):
    # Pins A,B,C, result O and carry K. A list is a bit mask.
    lists=[BOOL]*5
    edges={}
    def node(mask=BOOL):
        lists.append(mask)
        return len(lists)-1
    def edge(x,y,r=2):
        pair=tuple(sorted((x,y)))
        assert x!=y and pair not in edges
        edges[pair]=r
    def neg(a):
        x=node()
        edge(a,x)
        return x
    def one(*args):
        ys=[]
        for i,b in enumerate(args):
            ai=1<<(2+i)
            x,y,z=neg(b),node(1|ai),node(2|ai)
            edge(x,y)
            edge(x,z)
            edge(y,z)
            for old in ys:
                edge(old,y)
            ys.append(y)
        q=node((4<<len(ys))-4)
        for y in ys:
            edge(y,q)
    def nand(a,b):
        u,v,w,x=[node() for _ in range(4)]
        one(u,v,w,x)
        one(neg(a),w,x)
        one(neg(b),v,x)
        return neg(x)
    def xor(a,b):
        c=nand(a,b)
        return nand(nand(a,c),nand(b,c)),c
    if k==INV:
        edge(0,3)
    elif k==AND:
        edge(nand(0,1),3)
    elif k==ADD:
        ab,c=xor(0,1)
        s,d=xor(ab,2)
        edge(s,3,1)
        edge(nand(c,d),4,1)
    elif k in (SHL,SHR):
        edge(nand(nand(0,neg(2)),nand(1,2)),3,1)
    elif k in (COPY,CHECK):
        edge(0,3,1)
    if k!=ADD:
        lists[4]=2
    assert len(lists)<=V
    return lists+[2]*(V-len(lists)),edges

TABLE=[template(k) for k in range(len(OPS))]
# A header of one instruction slot (instruction count), followed by local
# vertex masks (one byte) and local edge types (two bits), then instructions.
def tables():
    a=bytearray()
    for l,_ in TABLE:
        a.extend(l)
    for _,edges in TABLE:
        t=bytearray(V*V//4)
        for (x,y),r in edges.items():
            i=x*V+y
            t[i//4]|=r<<(2*(i%4))
        a.extend(t)
    return bytes(a)

class Word:
    def __init__(self,p,i):
        self.p,self.i=p,i
    def __bool__(self):
        raise TypeError("symbolic condition")
    def __and__(self,y):
        return self.p.emit(AND,self.i,self.p.num(y))
    __rand__=__and__
    def __invert__(self):
        return self.p.emit(INV,self.i)
    def __or__(self,y):
        return ~(~self & ~y)
    __ror__=__or__
    def __xor__(self,y):
        return (self & ~y) | (~self & y)
    __rxor__=__xor__
    def __add__(self,y):
        return self.p.emit(ADD,self.i,self.p.num(y))
    __radd__=__add__
    def __neg__(self):
        return ~self+1
    def __sub__(self,y):
        return self+(-y)
    def __rsub__(self,y):
        return y+(-self)
    def __rshift__(self,y):
        return self.p.shift(SHR,self,y)
    def __rrshift__(self,y):
        return self.p.shift(SHR,y,self)
    def __lshift__(self,y):
        return self.p.shift(SHL,self,y)
    def __rlshift__(self,y):
        return self.p.shift(SHL,y,self)
    def __mul__(self,y):
        assert type(y)==int and y>=0
        return sum(self<<i for i in range(y.bit_length()) if (y>>i)&1)
    __rmul__=__mul__

def nz(x):
    if type(x)==int:
        return int(x!=0)
    return (x|-x)>>(x.p.N-1)

def eq(x,y):
    return 1-nz(x-y)

def lt(x,y):
    # All order comparisons here involve signed differences of magnitude < 2^(N-1).
    z=x-y
    if type(z)==int:
        return int(z<0)
    return z>>(z.p.N-1)

def between(x,a,b):
    return (1-lt(x,a)) & (1-lt(b,x))

def pick(c,x,y=0):
    if type(c)==int:
        return x if c else y
    return (x & -c)|(y & (c-1))

def bits(x,i,w):
    return (x>>i)&((1<<w)-1)

def allof(xs):
    r=1
    for t in xs:
        r=r&t
    return r

def implies(a,b):
    return (1-a)|b

def mod7(x):
    # for nonnegative inputs <128. Totalize the unused track at a
    # missing (zero-coded) solid index before logical right shifts.
    x=pick(lt(x,0),0,x)
    x=(x&7)+((x>>3)&7)+(x>>6)
    for _ in range(2):
        x=pick(lt(x,7),x,x-7)
    return x

class Program:
    def __init__(self,d,e,p):
        self.d,self.e,self.p=d,e,p
        self.N=1<<e
        self.n=self.N//2
        self.B=1<<max(7,(8+3*e-1).bit_length())
        self.hdr=self.B+8*len(tables())
        self.hdr=((self.hdr+self.B-1)//self.B)*self.B
        self.ins=[]
        self.memo={}
        self.emit(ZERO)
        self.rom=self.emit(SELF)
        self.m=self.word(1)<<self.n
        self.D=self.word(1)<<(self.n//4)
        self.s=self.word(1)<<(4*(e-1))
        self.t=self.word(1)<<p
        self.R=self.t>>3
    def emit(self,k,a=0,b=0,c=0):
        data=k+(a<<8)+(b<<(8+self.e))+(c<<(8+2*self.e))
        assert data.bit_length()<=self.B
        if k not in (INPUT,COPY,CHECK) and data in self.memo:
            return self.memo[data]
        out=Word(self,len(self.ins))
        self.ins.append(data)
        self.memo[data]=out
        return out
    def word(self,v):
        if isinstance(v,Word):
            return v
        if v<0:
            return ~self.word(~v)
        if not v:
            return self.memo[ZERO]
        if v.bit_length()>self.B-8:
            assert v==(1<<self.B)-1
            return (self.word(1)<<self.B)-1
        return self.emit(LIT,v)
    def num(self,x):
        return self.word(x).i
    def shift(self,k,x,y):
        # Barrel shift amount is reduced modulo N. For constants emit
        # only the stages with nonzero selector.
        a,b=self.word(x),self.num(y)
        for i in range(self.e):
            if type(y)!=int or (y>>i)&1:
                a=self.emit(k,a.i,b,i)
        return a
    def image(self):
        size=self.B//8
        image=bytearray(self.hdr//8)
        image[:size]=len(self.ins).to_bytes(size,'little')
        data=tables()
        image[size:size+len(data)]=data
        for instruction in self.ins:
            image.extend(instruction.to_bytes(size,'little'))
        return bytes(image)

class Graph:
    """Evaluate from numeric parameters and ROM, or compile the same formulas."""
    def __init__(self,p,rom):
        self.p,self.rom=p,rom
        self.length=bits(rom,0,p.e)
        self.ports=2*p.d
        self.width=p.d+(1<<p.d)*(p.d+1)
        self.last=self.length-self.width*self.ports
    def decode(self,i):
        p=self.p
        w=i>>(9+p.e)
        h=bits(i,9,p.e)
        v=i&(V-1)
        valid=lt(w,self.length)
        at=p.hdr+pick(valid,w)*p.B
        op=bits(self.rom,at,p.B)
        k=op&255
        a,b,c=[bits(op,8+t*p.e,p.e) for t in range(3)]
        shl,shr=eq(k,SHL),eq(k,SHR)
        shift=shl|shr
        step=1<<pick(shift,c)
        j=pick(shl,h-step,h+step)
        ok=pick(shl,1-lt(h,step),lt(j,p.N))
        def pin(reg,r,site=3):
            return (((reg<<p.e)+r)<<9)+site
        connected=pick(eq(v,0),between(k,INV,COPY),
                       pick(eq(v,1),eq(k,AND)|eq(k,ADD)|(shift&ok),
                            eq(v,2)&(shift|(eq(k,ADD)&nz(h)))))
        parent=pick(eq(v,0),pin(a,h),
                    pick(eq(v,1),pick(shift,pin(a,j),pin(b,h)),
                         pick(shift,pin(b,c),pin(w,h-1,4))))
        mask=bits(self.rom,p.B+8*(k*V+v),8)
        mask=pick(lt(v,3)&(1-connected),2,mask)
        literal=pick(lt(h,p.B-8),bits(op>>8,h,1))
        truth=pick(eq(k,SELF),bits(self.rom,h,1),pick(eq(k,LIT),literal))
        mask=pick(eq(v,3)&(eq(k,ZERO)|eq(k,SELF)|eq(k,LIT)),2-truth,mask)
        mask=pick(eq(v,3)&eq(k,CHECK)&eq(h,0),1,mask)
        return valid,w,h,v,k,connected,parent,pick(valid,mask,2)
    def edge(self,i,j,di,dj):
        # i < j. A pin is wired to a strictly earlier bit slice.
        valid,w,h,v,k,con,source,_=dj
        loc=self.p.B+8*len(OPS)*V+2*((k*V+di[3])*V+v)
        local=bits(self.rom,loc,2)
        return pick(valid,pick(eq(i>>9,j>>9),local,con&eq(i,source)))
    def out(self,face,i):
        # low bit of each concatenated word first. Remaining ports use zero.
        e=self.p.e
        w=pick(lt(i,self.width<<e),self.last+face*self.width+(i>>e))
        return (((w<<e)+(i&((1<<e)-1)))<<9)+3

# Field widths. The two planar addresses use n bits each and z uses n+11.
# All other fields are in the last word. Zero is blank for optional data.
FIELDS=[('xFirst',1),('xLast',1),('yFirst',1),('yLast',1)]
for name,width in [('gap',6),('end',1),('offset',8),('index',3),
                   ('pulse',2),('list',2),('terminal',3),('before',3),('after',3)]:
    FIELDS.extend((name+str(a),width) for a in (0,1))
FIELDS.extend([('track',3),('mark',2),('flight',1)])
POS={}
PACK=0
for key,width in FIELDS:
    POS[key]=(PACK,width)
    PACK+=width

def unpack(x):
    return {k:bits(x,i,w) for k,(i,w) in POS.items()}

def pack(f):
    assert not (set(f)-set(POS))
    assert all(0<=v<1<<POS[k][1] for k,v in f.items())
    return sum(v<<POS[k][0] for k,v in f.items())

def centres(g):
    return eq(g,1+GAP//2)

def layout(p,graph,x,y):
    cube=p.d==3
    vg,sg,fg=(2,4,5) if cube else (1,2,3)
    def L(group,i):
        return 128+64*(p.D*group+i)
    hi=L(6 if cube else 3,p.s-1)+24
    z=[]
    for a,(r,t) in enumerate(((x,y),(y,x))):
        # r is transverse, t longitudinal
        pos=pick(1-lt(r,128),r-128)
        i=(pos>>6)&(p.D-1)
        on=eq(r&63,0)&(1-lt(r,128))
        def group(g):
            return on & between(r,L(g,0),L(g,p.D-1))
        bit=lt(i,p.s)
        top,bot=L(0,i),L(sg,i)
        low=group(fg)&bit&(1-lt(top+24,t))
        high=group(fg)&bit&(1-lt(t,bot-24))
        v=group(vg)&between(t,104,hi)
        tr=bit&between(t,104,hi)
        side=tr&(group(0)|group(sg))
        port=low|high
        face=pick(side,2*a+group(sg),2*(1-a)+high)
        check=pick(low,top+24-t,pick(high,t-(bot-24),t-104))
        extra=read=0
        if cube:
            if a==1:
                extra=tr&(group(1)|group(3))
                face=pick(extra,4+group(3),face)
            else:
                c0,c1=L(1,i),L(3,i)
                l0=group(6)&bit&between(t,c0-24,c0+24)
                l1=group(6)&bit&between(t,c1-24,c1+24)
                port=port|l0|l1
                face=pick(l0|l1,4+l1,face)
                check=pick(l0|l1,t-pick(l0,c0,c1)+24,check)
                read=pick((l0|l1)&eq(check,32),1+l1)
        transfer=side|extra
        live=v|transfer|port
        dec=graph.decode(i)
        z.append(dict(i=i,v=v,transfer=transfer,port=port,face=face,dec=dec,
                      active=live,count=live&eq(check,4),test=live&eq(check,8),
                      read=read,mask=pick(v,dec[-1],BOOL)))
    A,B=z
    relation=pick(A['v']&B['v'],pick(eq(A['i'],B['i']),1,
                  pick(lt(A['i'],B['i']),graph.edge(A['i'],B['i'],A['dec'],B['dec']))))
    for a,b in ((A,B),(B,A)):
        hit=(b['v']&eq(b['i'],graph.out(a['face'],a['i']))) | (
              b['port']&eq(b['face'],a['face'])&eq(b['i'],a['i']))
        relation=pick(a['transfer']&hit,1,relation)
    return z,relation

def residue(c):
    return pick(eq(c,7),1,c+1)

def encoded(i,j,k):
    # i,j = index + 1. Output permutation value + 1.
    m=0
    for a in range(1,7):
        m=pick(eq(i,a),k*a,m)
    special=0
    for a,value in enumerate((0,1,4,5,2,3,6)):
        special=pick(eq(k,a),value,special)
    return 1+mod7(pick(eq(i,7),special,m)+j-1)

def frame(g,h):
    return [g[h+'0'],g[h+'1']]

class Site:
    def __init__(self,p,graph,raw):
        self.addr=raw[:-1]
        self.raw=raw
        f=unpack(raw[-1])
        for name in ('gap','end','offset','index','pulse','list','terminal','before','after'):
            setattr(self,name,frame(f,name))
        self.first=[f['xFirst'],f['yFirst']]
        self.last=[f['xLast'],f['yLast']]
        self.track,self.mark,self.flight=f['track'],f['mark'],f['flight']
        self.plane=eq(raw[2],p.m*(S//2)+(p.m>>1)) if p.d==3 else 1
        self.lines,self.rel=layout(p,graph,*self.addr[:2])
        self.flags=[(self.first[a],self.last[a]) for a in range(2)]
        base=[eq(raw[-1]>>PACK,0),eq(raw[0]>>p.n,0),eq(raw[1]>>p.n,0)]
        if p.d==3:
            base.extend([eq(raw[2]>>(p.n+11),0),lt(raw[2],p.m*S)])
        base.extend([implies(self.plane,eq(self.flight,0)),
                     implies(1-self.plane,eq((raw[-1]>>4)&((1<<(PACK-5))-1),0))])
        g,h=map(nz,self.gap)
        ss=(1-g)&(1-h)
        mm=nz(self.rel)&h&(g|self.end[0])
        tests=[implies(eq(g,h),eq(self.track,0)),
               eq(nz(self.mark),mm),lt(self.mark,3)]
        for a in range(2):
            l=1-a
            lane=centres(self.gap[a])
            gap=nz(self.gap[a])
            c=self.lines[l]['count']
            live=self.lines[a]['active']
            endpoint=c&gap&(self.first[l]|self.last[l])
            listed=self.lines[a]['test']&gap&self.first[l]
            switch=eq(self.pulse[l],2)
            tests.extend([
                lt(self.gap[a],GAP+1),
                implies(gap,eq(self.first[a]|self.last[a]|self.end[a],0)),
                implies(ss,between(self.offset[a],1,SOLID)&nz(self.index[a])&
                        eq(self.end[a],eq(self.offset[a],SOLID))&
                        eq(self.first[a],eq(self.index[a],1)&eq(self.offset[a],SOLID//2+1))&
                        eq(self.last[a],eq(self.index[a],1)&eq(self.offset[a],SOLID//2))),
                implies(1-ss,eq(self.offset[a]|self.index[a],0)),
                eq(nz(self.pulse[a]),live&lane),lt(self.pulse[a],3),
                eq(nz(self.list[a]),listed),lt(self.list[a],3),
                implies(eq(self.list[a],1),1-eq(self.pulse[a],2)),
                eq(nz(self.terminal[a]),endpoint),
                eq(nz(self.before[a]),c&lane),eq(nz(self.after[a]),c&lane),
                implies(c&lane,eq(self.after[a],pick(switch,residue(self.before[a]),self.before[a]))),
                implies(endpoint&lane,eq(self.terminal[a],pick(self.first[l],self.before[a],self.after[a])))])
        marked=centres(self.gap[0])&centres(self.gap[1])&eq(self.mark,2)
        tests.append(implies(marked,pick(eq(self.rel,1),eq(*self.pulse),
                                          1-(eq(self.pulse[0],2)&eq(self.pulse[1],2)))))
        self.ok=allof(base)&implies(self.plane,allof(tests))

def track(s,a,entry):
    # a increases into (entry=1) or leaves (entry=0) a gap.
    o=s.offset[1-a]
    k=used=0
    for i,t in enumerate(TRACKS):
        hit=eq(o,t+1)
        k=pick(hit,i,k)
        used=used|hit
    pair=s.index[:]
    if entry:
        pair[a]=residue(pair[a])
    return pick(used,encoded(*pair,k))

def horizontal(s,t,a,p):
    l=1-a
    base=[eq(s.addr[l],t.addr[l]),
          eq(t.addr[a],(s.addr[a]+s.last[a])&(p.m-1)),
          eq(t.first[a],s.last[a]),eq(s.first[l],t.first[l]),eq(s.last[l],t.last[l])]
    if p.d==3:
        base.append(eq(s.addr[2],t.addr[2]))
    gs,gt=s.gap[a],t.gap[a]
    j=nz(s.gap[l])
    enter=(1-nz(gs))&nz(gt)
    exit=nz(gs)&(1-nz(gt))
    within=nz(gs)&nz(gt)
    ss=(1-nz(gs))&(1-nz(gt))&(1-j)
    cuts=s.last[a]
    tests=[eq(s.gap[l],t.gap[l]),eq(s.end[l],t.end[l]),
           eq(s.end[a],enter),implies(enter,eq(gt,1)),implies(exit,eq(gs,GAP)),
           implies(within,eq(gt,gs+1)),
           implies(ss,eq(t.offset[a],s.offset[a]+1)&eq(s.offset[l],t.offset[l])&
                   eq(s.index[a],t.index[a])&eq(s.index[l],t.index[l])),
           implies(enter&(1-j),eq(s.offset[a],SOLID)&eq(t.track,track(s,a,1))),
           implies(exit&(1-j),eq(t.offset[a],1)&eq(s.track,track(t,a,0))),
           implies(within,eq(s.track,t.track)&eq(s.list[a],t.list[a])&
                   eq(s.terminal[a],t.terminal[a])),
           implies(enter&nz(t.list[a]),eq(t.list[a],1+bits(s.lines[a]['mask'],(s.index[a]-1)&7,1))),
           implies(enter&nz(t.terminal[a]),eq(t.terminal[a],
                   pick(s.last[l],residue(s.index[a]),s.index[a]))),
           implies(nz(s.pulse[l])&nz(t.pulse[l]),eq(s.pulse[l],t.pulse[l])),
           implies(1-cuts,eq(s.after[l],t.before[l]))]
    if a==1:
        tests.extend([implies(enter&nz(t.mark)&s.end[0],eq(t.mark,1+eq(*s.index))),
                      implies(within&s.end[0],eq(s.mark,t.mark))])
    else:
        tests.append(implies(nz(gt)&j,eq(s.mark,t.mark)))
    return allof(base)&implies(s.plane,allof(tests))

def vertical(s,t,p,diagonal=False):
    z=s.addr[2]
    mid=p.m*(S//2)+(p.m>>1)
    start=(p.m*(3*S//4))+(p.m>>2)
    shift=between(z,start,start+p.D*(128*S)-1)
    if diagonal:
        return implies(shift,eq(s.flight,t.flight))
    def read(u,side):
        return eq(u.lines[0]['read'],side)&u.first[1]&eq(u.pulse[0],2)
    tests=[eq(t.addr[2],pick(eq(z,p.m*S-1),0,z+1)),
           implies(t.plane,eq(s.flight,read(t,1))),
           implies(s.plane,eq(t.flight,read(s,2))),
           implies(1-(s.plane|t.plane|shift),eq(s.flight,t.flight))]
    for a in range(2):
        tests.extend([eq(s.addr[a],t.addr[a]),eq(s.first[a],t.first[a]),eq(s.last[a],t.last[a])])
    return allof(tests)

def letter(p,graph,words):
    # Basic patch is compressed losslessly: offset of low corner and
    # at most 2^d intersected t-blocks, high choices in lexicographic order.
    d=p.d
    corners=list(product((0,1),repeat=d))
    assert len(words)==d+(d+1)*len(corners)
    origin=words[:d]
    high=[1-lt(x+2*p.R,p.t) for x in origin]
    tests=[eq(x>>p.p,0) for x in origin]
    data={}
    sites={}
    present={}
    for k,c in enumerate(corners):
        a=d+(d+1)*k
        raw=data[c]=words[a:a+d+1]
        here=present[c]=allof(high[i] for i,t in enumerate(c) if t)
        s=sites[c]=Site(p,graph,raw)
        tests.append(pick(here,s.ok,allof(eq(x,0) for x in raw)))
    for c in corners:
        for a in range(d):
            if c[a]:
                continue
            j=list(c)
            j[a]=1
            t=sites[tuple(j)]
            ok=horizontal(sites[c],t,a,p) if a<2 else vertical(sites[c],t,p)
            tests.append(implies(present[tuple(j)],ok))
        if d==3 and c[1:]==(1,0):
            j=(c[0],0,1)
            tests.append(implies(present[c]&present[j],vertical(sites[c],sites[j],p,True)))
    faces=[]
    for a,side in product(range(d),range(2)):
        lo=origin[:]
        lo[a]=(origin[a]+side)&(p.t-1)
        drop=side&eq(origin[a],p.t-1)
        both=1-lt(lo[a]+2*p.R-1,p.t)
        face=lo[:]
        for c in corners:
            j=list(c)
            j[a]=1
            if c[a]:
                face.extend(pick(both,v) for v in data[c])
            else:
                face.extend(pick(drop,v,u) for u,v in zip(data[c],data[tuple(j)]))
        faces.append(face)
    return allof(tests),faces

def build(d,e=27,p=256):
    assert d in (2,3) and e>=12 and 4<=p<(1<<(e-1))
    ctx=Program(d,e,p)
    graph=Graph(ctx,ctx.rom)
    inputs=[ctx.emit(INPUT) for i in range(graph.width)]
    ok,faces=letter(ctx,graph,inputs)
    ctx.emit(CHECK,ctx.num(ok))
    sources=[ctx.num(t) for face in faces for t in face]
    for i in sources:
        ctx.emit(COPY,i)
    image=ctx.image()
    assert len(image)*8<=ctx.N
    assert (len(ctx.ins)<< (e+9)).bit_length()<ctx.n//4
    assert 4*(e-1)<ctx.n//4 and graph.width*(1<<e)<=1<<(4*(e-1))
    assert ctx.n//4+16<ctx.n
    return ctx,image

class Numeric:
    def __init__(self,d,e,p,rom=0):
        self.d,self.e,self.p=d,e,p
        self.n=1<<(e-1)
        self.N=2*self.n
        self.m,self.D=1<<self.n,1<<(self.n//4)
        self.s,self.t,self.R=self.n**4,1<<p,1<<(p-3)
        self.B=1<<max(7,(8+3*e-1).bit_length())
        self.hdr=self.B+8*len(tables())
        self.hdr=((self.hdr+self.B-1)//self.B)*self.B
        self.rom=rom
        self.graph=Graph(self,rom)
    def accepts(self,words):
        if any(x<0 or x.bit_length()>self.N for x in words):
            return 0
        return letter(self,self.graph,words)[0]
    def match(self,u,v,axis):
        # Inputs already in the alphabet.
        return letter(self,self.graph,u)[1][2*axis+1]==letter(self,self.graph,v)[1][2*axis]

class ROM:
    """Little-endian random access for Graph. No read exceeds B bits."""
    def __init__(self,image,B):
        self.data,self.size=image,B//8+1
    def __rshift__(self,i):
        j=i//8
        return int.from_bytes(self.data[j:j+self.size],'little')>>(i%8)

def instance(d,e=27,p=256):
    context,image=build(d,e,p)
    return Numeric(d,e,p,ROM(image,context.B))

def manifest(d,e,p,save=False):
    ctx,image=build(d,e,p)
    if save:
        from pathlib import Path
        Path('rule'+str(d)+'.bin').write_bytes(image)
    return dict(d=d,e=e,p=p,n=ctx.n,word_bits=ctx.N,slot_bits=ctx.B,
        frame=S,solid=SOLID,gap=GAP,tracks=TRACKS,packed_bits=PACK,fields=POS,
        raw_address_bits=[ctx.n]*2+([ctx.n+11] if d==3 else []),
        raw_candidate_bits=d*ctx.n+(d-2)*11+PACK,
        physical_input_bits=(d+(d+1)*(1<<d))*ctx.N,
        physical_radius_power=p-3,stretch_power=p,block=str(S)+'*2^'+str(ctx.n+p),
        window='oriented sup balls; overlap match, radius R; balance for R+W<t',
        instructions=len(ctx.ins),opcodes=OPS,template_sizes=[len(e) for l,e in TABLE],
        used_vertices=len(ctx.ins)*ctx.N*V,log2_vertex_slots=ctx.n//4,
        port_bits=ctx.n**4,rom_bytes=len(image),rom_sha256=sha256(image).hexdigest())

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--e',type=int,default=27)
    cli.add_argument('--p',type=int,default=256)
    cli.add_argument('--binary',action='store_true')
    cli.add_argument('--reduced',action='store_true')
    opts=cli.parse_args()
    select_frame(opts.reduced)
    print(json.dumps([manifest(d,opts.e,opts.p,opts.binary) for d in (2,3)],indent=2))

