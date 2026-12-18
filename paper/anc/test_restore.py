import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
if not __debug__: raise RuntimeError('run with assertions enabled')
from itertools import product,combinations
from collections import Counter
from model import Reader,bench
from test_letters import raw_record,word

# B2: integer physical endpoints. These equations also work with algebraic lengths.
def restore_repeat(r,raw,i,j,o,left,right,length):
    v=r.axial(raw,i,j,o)
    if v<0 or right-left!=length[v&1]: return None
    width=v>>2
    a=r.axial(raw,i,j,0)&1
    origin=left-o*length[0]-(o>0)*a*(length[1]-length[0])
    return origin,origin+width*length[0]+a*(length[1]-length[0]),a,width

def endpoints(a):
    r=a.r
    t=1<<r.T
    q=(1967<<r.N)-1
    b=r.base()
    la=lb=1
    total=0
    for level in range(4):
        for i,j,f,raw in product(range(3),range(16),range(3),(0,91,q)):
            rec=raw_record(r,(raw,)*3,(f,)*3)
            A=int(f!=0 and raw==q and j==0)
            count=t-int(f==2 and raw==q and j==15)
            # Basis of the three affine branches, including interior and end.
            for pos in (0,1,2,count//2,count-2,count-1):
                x=-61+(la if A and pos else 0)+(pos-int(A and pos>0))*lb
                y=x+(la if A and pos==0 else lb)
                restored=restore_repeat(r,rec,i,j,pos,x,y,(lb,la))
                assert restored==(-61,-61+(count-A)*lb+A*la,A,count)
                assert restore_repeat(r,rec,i,j,pos,x,y+1,(lb,la)) is None
                total+=1
        la,lb=la+(b-2)*lb,la+(b-1)*lb
    print('B2: repeat endpoints from',total,'record cases at four length pairs, corrupt endpoints rejected')

def connected(nodes,edge):
    if not nodes: return False
    seen={next(iter(nodes))}
    while True:
        extra={i for i in nodes-seen if any(edge(i,j) for j in seen)}
        if not extra: return seen==nodes
        seen|=extra

def line(i,p):
    return i,tuple(x for j,x in enumerate(p) if j!=i)

def grids():
    # Boolean model of selected coordinate intervals. All patterns of three
    # bad-pair projections on two intervals, not just realizable hole sets.
    pts=list(product((0,1),repeat=3))
    lines=[(i,p) for i in range(3) for p in product((0,1),repeat=2)]
    support={s:{p for p in pts if line(s[0],p)==s} for s in lines}
    count=0
    for mask in range(1<<12):
        sel={j for i,j in enumerate(lines) if mask>>i&1}
        good=[p for p in pts if all(line(i,p) in sel for i in range(3))]
        # B2 uses complete crossings in each good slice and a common
        # selected normal line across two slices.
        if not all(any(p[i]==v for p in good) for i in range(3) for v in (0,1)): continue
        if not all(any(all(line(j,p) in sel for j in range(3) for p in support[s])
                       for s in sel if s[0]==i) for i in range(3)): continue
        for i,v in product(range(3),range(2)):
            s={t for t in sel if t[0]!=i and all(p[i]==v for p in support[t])}
            assert connected(s,lambda j,k:bool(support[j]&support[k]))
        assert connected(sel,lambda j,k:bool(support[j]&support[k]))
        count+=1
    # Any number of partners. Intersections of unrelated exclusions obey
    # the same union bound, checked by coefficients of an interval atom.
    for n in range(1,9):
        for bits in product((0,1),repeat=n):
            assert int(any(bits))<=sum(bits)
            assert int(not any(bits))>=1-sum(bits)
    print('B2: 4096 incidence patterns,',count,'with the crossing hypotheses, 510 union-bound atoms')

def faces(a):
    r=a.r
    q=(1967<<r.N)-1
    t=1<<r.T
    # Trials which share a selected line see the same report on each
    # side of a complete repeat face. Follow real shortened face words.
    count=0
    for i,flag in product(range(3),range(3)):
        flags=[1,1,1]
        flags[i]=flag
        wide=t-(flag==2)
        os=[12,12,12]
        os[i]=wide-1
        w=word(r,(q,)*3,(15,)*3,os,flags)
        nxt=[q]*3
        nxt[i]+=1
        js=[15]*3
        js[i]=os[i]=0
        z=word(r,nxt,js,os,flags)
        assert r.bond(i,w,z)
        for j in range(3):
            wrong=z^(1<<(1+j*(r.T+4)+4))
            assert not r.bond(i,w,wrong)
            count+=1
    print('B2: 9 reset faces with shared reports,',count,'wrong normal/transverse offsets rejected')

def boundary():
    # B3 common-corner stencils. Any nonconstant mask has a retained
    # cell and a missing one within one diagonal. They cannot both have
    # passing centres under common recognition.
    pts=list(product(range(2),repeat=3))
    for mask in range(1,255):
        good=[p for i,p in enumerate(pts) if mask>>i&1]
        missing=set(pts)-set(good)
        assert good and missing
        for p in good:
            for q in missing: assert max(abs(i-j) for i,j in zip(p,q))<=1
    # Mixed bins (2), hole (1), regular (0), with each of two assignments.
    edges=[(p,q) for p,q in combinations(pts,2) if sum(x!=y for x,y in zip(p,q))==1]
    checked=0
    for sample in product(range(3),repeat=8):
        colors=dict(zip(pts,sample))
        for choose in range(2):
            cells={p for p,c in colors.items() if (choose if c==2 else c)}
            if len(cells)>4: cells=set(pts)-cells
            v=len(cells)
            if v==0: continue
            changes=[(p,q) for p,q in edges if (p in cells)!=(q in cells)]
            assert all(2 in (colors[p],colors[q]) or colors[p]!=colors[q] for p,q in changes)
            sizes=[len({line(i,p) for p in cells}) for i in range(3)]
            assert v*v<=sizes[0]*sizes[1]*sizes[2]
            assert (5*len(changes))**3>=v*v
            assert len(changes)>=max(sizes)-v//2
            checked+=1
    # Unit-bin proof constants for arbitrary positive v<=m^3/2:
    # v/m <= 2^(-1/3) v^(2/3) < 4/5 v^(2/3).
    assert 5**3<2*4**3
    # Each internal line is full, absent or has a transition. This
    # induction has only four endpoint/current-membership pairs.
    for first,prev,now,changed in product(range(2),repeat=4):
        if not changed and prev!=first: continue
        assert (changed or prev!=now or now==first)
    print('B3: 254 boundary masks, 6561 ternary bins,',checked,'nontrivial assigned cuts')

def run():
    a=Reader(16,bench(n=32))
    endpoints(a)
    grids()
    faces(a)
    boundary()
if __name__=='__main__': run()

