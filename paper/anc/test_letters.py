import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
if not __debug__: raise RuntimeError('run with assertions enabled')
from itertools import product
from collections import Counter
from fractions import Fraction
from math import isqrt
from model import Reader,bench
from reference import printer
import energy

O=(0,0,0)
def raw_record(r,coords,flags=O,cmd=0,flight=0,e=0,res=0):
    x,y,z=coords
    fields=(x%1967==0)+2*(x%1967==1966)+4*(y%1967==0)+8*(y%1967==1966)+(flight<<71)
    info=r.make_visible(e,res,sum(v<<(2*i) for i,v in enumerate(flags)),cmd)
    return (x//1967)+((y//1967)<<r.N)+(z<<(2*r.N))+(fields<<(3*r.N+11))+(info<<r.A)

def assemble(r,start,records):
    v=0
    for j in reversed((13,)+tuple(i for i in range(27) if i!=13)):
        if j in records:
            q=records[j]
            v=(v<<r.extent(q))+q
    return (v<<(1+r.START))+(start<<1)

def word(r,origin,js,os,flags=O,cmd=0,flight=None):
    # Generate the materialized report union by walking from its low corner.
    q=1967<<r.N
    t=1<<r.T
    start=sum((j+(o<<4))<<((r.T+4)*i) for i,(j,o) in enumerate(zip(js,os)))
    disps=[]
    for x,j,o,f in zip(origin,js,os,flags):
        s=set()
        for _ in range(r.SIDE):
            for u in range(-2,3): s.add((j+u)//16)
            w=t-(j==15 and x==q-1 and f==2)
            assert 0<=o<w
            o+=1
            if o==w:
                j+=1
                o=0
        disps.append(sorted(s))
    records={}
    for d in product(*disps):
        v=tuple((x+y)%q for x,y in zip(origin,d))
        chart=tuple(f if 0<=x+y<q else 0 for x,y,f in zip(origin,d,flags))
        command=cmd if all(0<=x+y<q for x,y in zip(origin,d)) else 0
        records[r.delta(*d)]=raw_record(r,v,chart,command,flight(d) if flight else 0)
    return assemble(r,start,records)

def terminal(r,sequences):
    ans=1
    for i,seq in enumerate(sequences):
        assert len(seq)==r.SIDE
        for j,value in enumerate(seq):
            ans+=value<<((r.SIDE*i+j)*r.AX+1)
    return ans

def constant_terminal(r):
    return terminal(r,[[int(r.SIGN==1)]*r.SIDE]*3)

def boundaries(a):
    r=a.r
    t=1<<r.T
    q=1967<<r.N
    trials=0
    for i,f,u,j in product(range(3),range(3),range(3),range(16)):
        x=(27,0,q-1)[u]
        data=raw_record(r,(x,)*3,(f,)*3)
        for off in (-1,0,1,t-3,t-2,t-1,t):
            v=r.axial(data,i,j,off)
            expected=printer.axial(f,u,j,off,t)
            if expected is None: assert v==-1
            else: assert (v>>2,v&1,v>>1&1)==expected[:3]
            trials+=1
    for flags in product(range(3),repeat=3):
        widths=tuple(t-(f==2) for f in flags)
        for ends in ((1,1,1),(1,2,3),(2,3,4)):
            os=tuple(x-y for x,y in zip(widths,ends))
            origin=(q-1,)*3
            w=word(r,origin,(15,)*3,os,flags)
            assert r.chart_ok(r.low(w>>1,r.START),w>>(1+r.START))
            for i in range(3):
                x=list(origin)
                offsets=list(os)
                js=[15]*3
                fs=list(flags)
                offsets[i]+=1
                if offsets[i]==widths[i]:
                    offsets[i]=js[i]=0
                    x[i]=q
                adj=word(r,x,js,offsets,fs)
                assert r.bond(i,w,adj),(flags,ends,i)
                assert not r.bond(i,w,w)
                if ends==(1,1,1):
                    b=r.basic_at(w,r.MID)
                    assert b&32767==0  # reset into next raw, all residues zero
            if flags in ((1,2,1),(2,2,2)) and ends==(1,1,1): assert r.valid(w)
    # A of either length. Blank in next subcell.
    for flags in product(range(3),repeat=3):
        w=word(r,(q-1,)*3,O,O,flags)
        assert r.basic_at(w,r.position(-1,-1,-1))&7==sum((v!=0)<<i for i,v in enumerate(flags))
        assert r.basic_at(w,r.MID)&7==0
    print('Axial:',trials,'endpoint cases, 243 overlapping resets, all flag intersections')
    # During a shift the diagonal copies. A straight-copy mutant must lose.
    z=3*q//4
    v=(117,91,z)
    shifted=word(r,v,(8,0,15),O,flight=lambda d:int(d[1]+d[2]==0))
    straight=word(r,v,(8,0,15),O,flight=lambda d:int(d[1]==0))
    assert r.valid(shifted) and not r.valid(straight)
    vm=a.emulator()
    assert vm.run('chart_ok',r.low(shifted>>1,r.START),shifted>>(1+r.START))
    assert not vm.run('chart_ok',r.low(straight>>1,r.START),straight>>(1+r.START))
    for h in (z-1,z,z+128*1967*(1<<(r.N//4))-1,z+128*1967*(1<<(r.N//4))):
        on=z<=h<z+128*1967*(1<<(r.N//4))
        for x,y in product(range(2),repeat=2):
            s=raw_record(r,(129,101,h),flight=x)
            t0=raw_record(r,(129,101,h+1),flight=y)
            t1=raw_record(r,(129,100,h+1),flight=y)
            assert r.raw_bond(s,t0,2)==(on or x==y)
            assert r.raw_bond(s,t1,3)==(not on or x==y)
    print('Shift: straight/displaced at both slab boundaries, 32 signal pairs and two generated charts')

def ports(a):
    r=a.r
    w=constant_terminal(r)
    idle=word(r,(271,392,21),(8,)*3,(10,)*3)
    assert r.valid(w) and r.valid(idle)
    for i in range(3): assert not r.bond(i,w,idle)
    assert not r.valid(idle|(1<<(r.START+1+r.A+r.HEAD)))
    # A later raw record is read by contact before its own site test.
    corner=word(r,(21,22,23),(15,8,8),O)
    bad=corner|(((1<<64)-1)<<(1+r.START+2*(r.A+r.HEAD)-64))
    assert not r.valid(bad) and not a.emulator().run('chart_ok',r.low(bad>>1,r.START),bad>>(1+r.START))
    assert not r.valid(w|(1<<(3*r.AX*r.SIDE+1)))
    for i in range(3):
        for x in (0,1,(1<<(r.U+r.H))-2,(1<<(r.U+r.H))-1):
            index=r.axis_const(23)+((x-23)<<(r.G*i))
            nxt=r.move3(index,i,1,r.H+r.U)
            for src in (idle,w):
                v=r.face(index,src,i,1)
                assert v==r.face(nxt,src,i,0) if src==w or x!=(1<<(r.U+r.H))-1 else v!=r.face(nxt,src,i,0)
                assert v!=r.face(r.move3(nxt,(i+1)%3,1,r.H+r.U),src,i,0)
                assert v!=r.face(nxt,w if src==idle else idle,i,0)
                assert v>>(6*r.G)==(r.crop(src,i,1) if x+1==1<<(r.U+r.H) else src)
    vm=a.emulator()
    for v in (idle,):
        ok,out=a.direct(0,v)
        assert ok and vm.run('boot',v<<(3*r.G)) and out==tuple(vm.outputs)
    assert not vm.run('boot',1<<(r.H+r.U))
    test=idle | (1<<(1+r.START+3*r.N+11+40))
    assert not r.valid(test) and not vm.run('boot',test<<(3*r.G))
    # Expose the target only at the correct index.
    target=(3<<(r.H+r.U-2))+(1<<(r.U-1))
    for choices,types in product(product((-1,0,1),repeat=3),range(8)):
        index=sum((target+d)<<(r.G*i) for i,d in enumerate(choices))
        expected=sum((1+((types>>i)&1))<<(2*i) for i,d in enumerate(choices) if not d)
        assert r.flags_for(index,types)==expected
    print('Ports: whole/cut in 3 orientations, 216 slice cases, active boot, wrong mode/index/pulse/padding rejected')

def algebra():
    for sign in (-1,1):
        a=Reader(16,bench(sign=sign,n=32))
        r=a.r
        t=constant_terminal(r)
        assert r.valid(t)
        d=r.mesh(r.base())
        minus,plus=(r.density(r.base(),d,e) for e in (-1,1))
        for typ,u in product((0,1),(0,d,2*d)):
            f=typ+(u<<2)
            limit=u+sign*(typ*d-(plus if sign>0 else minus))
            for v in (0,limit-1,limit,limit+1,2*d):
                if 0<=v<=2*d:
                    assert r.terminal_bond(f,v<<2,d,minus,plus)==(v<=limit)
        for flag in (0,1):
            assert not r.axis_ok(flag+((2*d+1)<<2),d,minus,plus)
        assert not r.terminal_ok(t^2)
        costs=energy.translate(r,lambda *v:t,'U',16383)
        assert costs==dict(F=(3 if sign==1 else 0,0),K=(1,0),J_mismatch=0,enabled=True,J_rows=(('Z',((O,16383),)),))
        assert energy.site(r,t,'R')==dict(F=(3 if sign==1 else 0,-3*sign),K=(1,0))
        idle=word(r,(221,81,19),(9,)*3,(41,)*3)
        assert energy.row_terms(r,idle,0,True)==() and energy.row_terms(r,idle,1,True)
        for bad,loss in (((0,1,0),1),((10,10,10),0)):
            e=energy.translate(r,lambda *v:idle if v==bad else t,'U',0)
            assert e['J_mismatch']==loss and not e['enabled'] and not e['J_rows']
        for label in (0,1,2):
            w=word(r,O,O,O,cmd=label)
            assert r.valid(w)
            for i in (0,1,2):
                bit=r.basic_at(w,r.position(i-1,-1,-1))
                assert r.low(bit>>15,r.CMD)==((0,0,0),(2,0,0),(1,1,0))[label][i]
            w=word(r,O,O,(1,0,0),cmd=label)
            # centre elsewhere, slow label blank
            assert energy.site(r,w,'U')['K']==(0,0)
        if sign<0:
            vm=a.emulator()
            assert vm.run('boot',t<<(3*r.G),limit=12000000)
            assert tuple(vm.outputs)==a.direct(0,t)[1]
            assert a.direct(0,t)[1][0]>>18==1
            assert a.direct(1,t)[1][0]>>18==0
    a=Reader(16,bench(n=32,both=True))
    r=a.r
    b=r.base()
    d=r.mesh(b)
    rho={e:r.density(b,d,e) for e in (-1,1)}
    # Quadratic comparison via an enclosing dyadic interval.
    D=1<<(d.bit_length()+16)
    lo=(D*b-isqrt(D*D*(b*b-4))-1)//2
    assert d//2<8*b**26<=d
    for e in (-1,1):
        eps=[e*(rho[e]*D-d*u) for u in (lo,lo+1)]
        assert d*(lo+1)**26<min(eps)*D**25 and max(eps)*D**25<2*d*lo**26
    m=isqrt(b**5)
    assert m+2<1<<(3*r.T) and r.root(b**5)==m
    # Verify all signs/types on the exact inequality boundary.
    for signs,typs in product(product((-1,1),repeat=3),product((0,1),repeat=3)):
        axes=[]
        triple=0
        for i,(s,typ) in enumerate(zip(signs,typs)):
            u=d
            v=u+s*(typ*d-rho[s])
            f=typ+2*(s<0)+(u<<2)+(v<<(r.P+2))
            assert r.axis_ok(f,d,rho[-1],rho[1])
            assert not r.axis_ok(f+(1<<(r.P+2)),d,rho[-1],rho[1])
            assert r.terminal_bond(f,((v<<2)+(f&2)),d,rho[-1],rho[1])
            assert not r.terminal_bond(f,((v<<2)+(f&2))^2,d,rho[-1],rho[1])
            triple+=f<<(i*r.AX)
            axes.append((s,typ,u,v))
        got=r.terminal_command(triple)
        (slow,fast),Q=printer.terminal(b,d,rho,axes,True)
        assert got==slow+(r.label(*fast[1:])<<2 if fast[0] else 0)
        assert r.command_ok(got)
    # A full negative terminal word with u=0 on B has H_c=3 p w_B^2.
    neg=terminal(r,[[2]*r.SIDE]*3)
    assert r.valid(neg)
    c=r.terminal_command(r.terminal_center(neg))
    assert c&3==1 and (c>>2)&3==3
    num=(b*b-2,-b)
    z=energy.qmul((0,3),energy.qmul(num,num,b),b)
    assert energy.fast_value(r,c>>2)==tuple(Fraction(x,(b*b-4)**2) for x in z)
    assert a.direct(0,neg)[1][0]==0
    where=r.axis_const((7<<(r.H+r.U-3))+(1<<(r.U-1)))
    assert a.direct(where,neg)[1][0]==c<<18
    vm=a.emulator()
    assert vm.run('boot',(neg<<(3*r.G))+where,limit=12000000)
    assert tuple(vm.outputs)==a.direct(where,neg)[1]
    print('R8: combined negative terminal through',vm.steps,'bytecode steps, all output words agree')
    # All fast branch classes, especially the last A, first B, and end.
    for label in ((0,),(1,),(2,),(3,1,1,3),(3,3,m*m+4,m*m-2),(3,64,r.low(c>>11,r.C),c>>(11+r.C))):
        f=label[0] if len(label)==1 else r.label(*label[1:])
        for i in (0,1,2,3,4,b-2,b-1,b,m-1,m):
            y=printer.fast_child(label,i,b)
            expect=y[0] if len(y)==1 else r.label(*y[1:])
            assert r.fast_child(f,i,b)==expect
            assert r.emit_label((f<<2)+1,1,i+2)==expect<<2
    for label in (1,2):
        value=energy.fast_value(r,label)
        lhs=energy.qmul(value,(b,-1),b)
        rhs=tuple(x+(b-3+label)*y for x,y in zip(energy.fast_value(r,1),energy.fast_value(r,2)))
        assert lhs==rhs
    for z in range(3):
        a0,b0=int(z==1),int(z==2)
        for i in range(17):
            assert (a0+b0)**2==(0 if not z else 1<<((i+(z==2))//2*2))
            a0,b0=2*b0,a0
    print('Markers: 64 sign/type boundaries, dyadic inequalities, 60 fast positions, 51 slow ages')
    print('Energy: U and R both signs, R8 exact fast weight, private Z, near and remote collar failures, terminal boot')

def run():
    a=Reader(16,bench(n=32))
    boundaries(a)
    ports(a)
    algebra()
if __name__=='__main__': run()

