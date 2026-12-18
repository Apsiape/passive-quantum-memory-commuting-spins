import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
if not __debug__: raise RuntimeError('run with assertions enabled')
from collections import Counter
from itertools import product
import ap
from model import Reader,bench
from test_letters import raw_record,assemble
from test_css import desc
import energy
from reference import paint,check

def raster():
    # Independent AP raster, all varying positions (no large-alphabet hashes
    # used to decide equality). Its internal record() compares Counters first.
    paint.frame(1967)
    a={}
    paint.body(a)
    paint.cuts(a)
    paint.layers(a)
    assert len(a)==8+532+42
    print('AP raster: full 1967 frame,',len(a),'classes,',sum(v[0] for v in a.values()),'exact histogram comparisons/settings')

def plane():
    # Actual equality at a free input vertex, both legal colours. Keep
    # physical words, including all deterministic fields and shifts.
    a=Reader(16,bench(n=512))
    r=a.r
    vertex=(2<<a.c.e+9)+3
    graph=a.graph()
    assert graph.decode(vertex)[-1]==3
    x=128+64*((2<<(r.N//4))+vertex)
    height=1967<<(r.N-1)
    addr=x+(x<<r.N)+(height<<(2*r.N))
    start=sum((8+16*5)<<((r.T+4)*i) for i in range(3))
    vis=r.make_visible(0,0,42,0)
    def symbol(i,j,u,v):
        fields=ap.pack(dict(gap0=21,gap1=21,pulse0=1+(u==i),pulse1=1+(v==j),mark=1+(i==j)))
        return addr+(fields<<(3*r.N+11))+(vis<<r.A)
    previous=None
    accepted={}
    for u in range(2):
        hist=Counter()
        for i,j in product(range(7),repeat=2):
            z=symbol(i,j,u,u)
            if z not in accepted:
                w=assemble(r,start,{13:z})
                assert r.valid(w)
                accepted[z]=w
            hist[accepted[z]]+=1
        if previous is not None: assert hist==previous
        previous=hist
    assert sorted(previous.values())==[1,6,6,6,30]
    assert not r.raw_ok(symbol(0,0,0,1))
    assert a.emulator().run('raw',vis,r.low(symbol(0,0,0,0),r.A),0,4)
    print('Printed words: both input colours at all 49 marked/unmarked crossings, forbidden mismatch rejected')

def pipeline():
    # Nonempty terminal chamber -> protected pair -> genuine local letter.
    a=Reader(16,bench(n=32,h=1024,cat=768))
    r=a.r
    q=r.record(r.MID<<14,2,0)
    v=r.axis_const(16384*17**3)
    number=r.ordinal(q,v,0)
    dest=r.placement(number,0,v)
    def circuit(center):
        color=r.colour(r.record(r.MID<<14,2,r.fold_res(center)),1)
        return (center<<r.U)+r.axis_const(color)
    index=circuit(dest)
    real=circuit(v)
    terminal=r.make_e(0,index)
    assert terminal==q and r.make_e(q,index)==0
    assert r.make_e(q,real)==terminal and r.make_e(0,real)==0
    # The two complete one-qubit windows exchanged places. Strip tags
    # by construction, never from compared words.
    assert r.fold_res(index)==r.fold_res(real)
    c=r.colour(r.record(r.MID<<14,2,r.fold_res(index)),2)
    chart=((4*c+1)*1967+100,)*3
    start=sum((8+16*10)<<(i*(r.T+4)) for i in range(3))
    def output(patch,where):
        raw=raw_record(r,chart,e=patch,res=r.fold_res(where))
        return assemble(r,start,{13:raw})
    un=output(terminal,index)
    used=output(r.make_e(q,real),real)
    assert un==used and r.valid(un)
    assert Counter((un,output(0,real)))==Counter((used,output(0,index)))
    slots=desc(r,r.basic_at(un,r.MID)>>(15+r.CMD))
    assert [k for k,_ in slots]==list('QXXXQ')
    for i in range(3):
        expected=(('X',(((0,0,0),0),(tuple(int(j==i) for j in range(3)),0))),
                  ('Z',(((0,0,0),i+1),)))
        assert energy.row_terms(r,un,i+1,True)==expected
    assert not energy.row_terms(r,un,0,True) and not energy.row_terms(r,un,4,True)
    print('End to end: sparse Q and switched ticket, two E outputs, exchanged equal physical windows, QXXXQ rows')

def formal():
    # A4 in the generator's own encoding. Distinct observer coefficients
    # are basis vectors indexed by entire retained streams. Include induced
    # qubits; no cancellation by comparing the number of rows.
    r=Reader(16,bench(n=32)).r
    K=r.MID<<14
    x=r.ref(r.MID,K)
    y=r.ref(r.MID,K+1)
    atoms=[r.record(K+i,kind,0) for i,kind in enumerate((2,2,1+4*(x+(y<<20)),3+4*(x+(y<<20))))]
    checks=0
    for pattern,visible in product(range(16),repeat=2):
        def stream(mask):
            v=0
            for i in range(3,-1,-1):
                if mask>>i&1: v=r.prepend(v,atoms[i])
            return v
        def obs(mask):
            a=r.restrict(stream(mask))
            return tuple(r.find(a,K+i) for i in range(4) if visible>>i&1)
        net=Counter({obs(pattern):1})
        net[obs(0)]-=1
        for i in range(4):
            if not pattern>>i&1: continue
            tail=pattern&(-1<<i)
            net[obs(tail)]-=1
            net[obs(tail-(1<<i))]+=1
        assert all(v==0 for v in net.values())
        checks+=1
    print('A4: exact deletion coefficients on',checks,'pattern/observer pairs with induced qubits')

def run():
    check.start()
    check.axes()
    check.commands()
    check.chambers()
    check.ports()
    check.body()
    check.cuts()
    check.motion()
    plane()
    pipeline()
    formal()
    raster()
if __name__=='__main__': run()

