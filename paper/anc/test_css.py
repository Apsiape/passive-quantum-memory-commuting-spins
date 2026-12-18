import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
if not __debug__: raise RuntimeError('run with assertions enabled')
from itertools import product
from collections import Counter
from model import Reader,bench
from reference import material as dm
from reference import printer as ref

O=(0,0,0)
def pack(r,data,res=lambda u:(0,0,0)):
    out=0
    for u,desc in sorted(data.items()):
        for slot,(name,targets) in enumerate(desc):
            k=(r.position(*u)<<14)+slot
            word=' XQZ'.index(name)
            for j,(v,q) in enumerate(targets):
                word|=(1+q+(r.delta(*v)<<14))<<(2+20*j)
            out=r.prepend(out,r.record(k,word,sum(v<<(4*j) for j,v in enumerate(res(u)))))
    return r.reverse(out)

def desc(r,site):
    cells=[]
    assert site>=0
    while site:
        q=r.row(site)
        targets=[]
        v=q>>2
        while v:
            a=(v&1048575)-1
            point=r.displacement(a>>14)+r.MID
            targets.append((tuple(r.coord(point,j) for j in range(3)),a&16383))
            v>>=20
        cells.append((' XQZ'[q&3],tuple(targets)))
        site=site>>r.REC
    return tuple(cells)

def compare(r,vm):
    seen=set()
    for dim,pins,ends,hull in product((1,2,3),range(8),range(8),range(8)):
        for mask in (0,1,2,3,4,5,6):
            needed={1:1,2:2,3:3}[dim]
            want=hull==7 and mask&~ends==0 and (pins&~mask).bit_count()>=needed
            assert bool(r.shape(hull+8*ends+64*pins,dim,mask))==want
    # Two common qubits, plus a translated rod on another anchor.
    v=(1,0,0)
    base={O:(('Q',()),('Q',()),('X',((O,0),(O,1))),('Z',((O,0),(O,1))))}
    cross={O:(('Q',()),('X',((O,0),(v,0))),('Z',((O,0),(v,0)))),v:(('Q',()),)}
    singles={O:(('X',()),('Q',()),('Z',()))}
    n=0
    for stage,data in product(range(3),(base,cross,singles)):
        assert dm.css(data)
        def res(u): return tuple((x+2*i)%16 for i,x in enumerate(u))
        a=pack(r,data,res)
        assert r.css(a,6,1)
        shift=(r.H,r.U,r.N)[stage]
        dil=1<<shift
        # Final units are groups of list-aligned boxes. Use a surrogate
        # pitch of 9 fine points/box without changing ANY relative endpoint.
        pitch=9 if stage==2 else 1
        s=1 if stage==0 else dil>>30
        def origin(u): return tuple(x*dil*pitch for x in u)
        charts=[]
        for u,items in data.items():
            for j,(kind,_) in enumerate(items):
                k='XQZ'.index(kind)
                if stage==2: k=2-k
                c=k*16384+j
                for x in res(u): c=17*c+x
                start=tuple(x+c*s*pitch for x in origin(u))
                charts.append(start)
        tests=set()
        for c in charts:
            for delta in ((0,0,0),(1,1,1),(-1,0,0),(0,1,0),(1,0,1),
                          (s*pitch-1,)*3,(s*pitch-2,)*3,(s*pitch,)*3):
                tests.add(dm.plus(c,delta))
        for i in range(3):
            tests.add(tuple(charts[-1][j] if i==j else charts[0][j] for j in range(3)))
        for p in sorted(tests):
            if min(p)<0: continue
            point=sum((v//pitch)<<(r.G*i) for i,v in enumerate(p))
            edge=sum((min(v%pitch,2)+4*min(pitch-1-v%pitch,2))<<(4*i)
                     for i,v in enumerate(p))
            out=r.half(a,point,edge,stage)
            got=desc(r,out)
            want=dm.half(data,s*pitch,origin,res,stage==2,(p,p)).get(p,())
            assert got==want,(stage,data,p,got,want)
            for name,refs in got: seen.add((stage,name))
            n+=1
            if data==singles and p==charts[1]:
                assert vm.run('half',a,point,edge,stage)==out
    assert len(seen)==9,seen
    print('CSS: 10752 mask cases,',n,'focused queries against the tuned construction, all three stages and all row kinds')

def restrictions(r,vm):
    # Atom deletion must keep induced qubits, including earlier slots.
    complete=pack(r,{O:(('Q',()),('Q',()),('X',((O,0),(O,1))),('Z',((O,0),(O,1))))})
    assert r.css(complete,1,0)
    q=[r.get(complete,i,r.REC) for i in range(4)]
    assert not r.css(q[2],1,1)
    assert r.ticket_ok(q[2])
    for mask in range(1,16):
        v=0
        for j in reversed(range(4)):
            if mask>>j&1: v=r.prepend(v,q[j])
        assert r.ticket_ok(v)
        plus=r.restrict(v)
        neg=r.restrict(v>>r.REC)
        assert r.css(plus,2,1) and r.css(neg,2,1)
        assert r.nqubits(plus)==(2 if mask&12 else mask.bit_count())
        assert r.logical(plus)==r.nqubits(plus)-(mask>>2).bit_count()
        assert vm.run('restrict',v)==plus and vm.run('logical',plus)==r.logical(plus)
    # Same check twice is dependent. Malformed keys, duplicate targets,
    # opposite pair with one common qubit and collisions must be rejected.
    K=r.MID<<14
    z=r.record(K+4,r.row(q[3]),0)
    assert r.logical(complete+(z<<(4*r.REC)))==0
    assert r.logical(r.restrict(r.prepend(z,q[3])))==1
    assert not r.ticket_ok(r.prepend(q[2],q[2]))
    assert not r.ticket_ok(r.prepend(q[2],q[3]))
    x=r.ref(r.MID,K)
    assert not r.ticket_ok(r.record(K+3,1+4*(x+(x<<20)),0))
    assert not r.css(r.prepend(r.record(K+3,3+4*x,0),q[2]),1,2)
    assert r.restrict(r.record(K,1+4*x,0))<0
    for n in (10,11):
        z=0
        for i in range(n,0,-1): z=r.prepend(z,r.record(K+i,1+4*x,0))
        assert r.ticket_ok(z)==(n==10)
    print('CSS: all 15 nonempty deletions, dependencies, implied earlier qubits, degree boundary and corruptions')

def installations():
    a=Reader(16,bench(n=32,h=1024,cat=768))
    r=a.r
    k=r.MID<<14
    atom=r.record(k,2,0)
    parent=atom
    h=1<<r.H
    # This actual sparse Q is produced at the Q colour, in all three axes.
    v=r.axis_const(16384*17**3)
    assert r.suffix(parent,v,k)==atom
    assert r.switch(parent,v,atom)==0 and r.switch(0,v,atom)==atom
    assert a.emulator().run('switch',0,v,atom)==atom
    for mask,phase in product(range(7),range(16)):
        point=sum(((3*h//4+phase-8) if (mask>>i)&1 else (i+phase))<<(i*r.G)
                  for i in range(3))
        ordinal=r.ordinal(atom,point,mask)
        assert r.reference(ordinal,mask)==point
        dest=r.placement(ordinal,mask,point)
        assert r.fold_res(dest)==r.fold_res(point)
        assert r.chamber_site(0,dest)==atom
        for i in range(3):
            x,y=r.get(point,i,r.G),r.get(dest,i,r.G)
            if mask>>i&1: assert x==y
            else: assert h//3<y<h//2
        assert r.chamber_site(0,dest+1)==0
    ordinal=r.ordinal(atom,v,0)
    dest=r.placement(ordinal,0,v)
    assert r.chamber_site(parent,dest)==0 and r.chamber_site(0,dest)==atom
    left=r.path_origin(ordinal,0,0)
    # In the used case k*=1 and the chosen restriction has k=0.
    for owner in (0,parent):
        for i in range(2):
            start=left+((512*i)<<r.G)
            l=desc(r,r.chamber_site(owner,start))
            t=desc(r,r.chamber_site(owner,start+512))
            assert len(l)==(3 if i==0 else 2)
            assert len(t)==1+(i==(0 if owner else 1))
    for pin in (0,1):
        profiles=[]
        for i in (0,1):
            row=[desc(r,r.path_site(x,512*i,0,pin)) for x in range(-4,517)]
            profiles.append(row)
            assert all(row[x+4][1]==('Z',((O,0),((1,0,0),0))) for x in range(512))
        windows=Counter((x%16,tuple(row[x:x+9])) for row in profiles for x in range(513))
        if pin: assert windows==old
        old=windows
    print('Chambers: inverse lookup in 112 placement cases, actual used/unused switch and both 512-edge pin histograms')

def run():
    a=Reader(16,bench(n=32,u=31))
    vm=a.emulator()
    compare(a.r,vm)
    restrictions(a.r,vm)
    installations()
if __name__=='__main__': run()

