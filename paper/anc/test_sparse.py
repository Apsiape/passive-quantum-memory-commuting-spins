import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
if not __debug__: raise RuntimeError('run with assertions enabled')
from itertools import product
from math import isqrt
import query,sparse,energy
from model import Reader,bench
from test_letters import word,terminal

def arithmetic():
    threshold=sparse.SMALL
    sparse.SMALL=4
    try:
        import operator
        cases=0
        for x,y in product((-71,-46,-33,-32,-31,-2,-1,0,1,2,8,21,32,41,126),repeat=2):
            a,b=(sparse.norm(sparse.flips(i)) for i in (x,y))
            for f in (operator.and_,operator.or_,operator.xor,operator.add,operator.sub,
                      operator.mul,operator.lt,operator.ge,operator.eq):
                z=f(a,b)
                assert sparse.flips(z)==sparse.flips(f(x,y)),(x,y,f,z)
                cases+=1
            assert a%7==x%7
            for n in (0,1,2,4,8,9):
                assert sparse.flips(sparse.left(a,n))==sparse.flips(x<<n)
                assert sparse.flips(a>>n)==sparse.flips(x>>n)
    finally: sparse.SMALL=threshold
    print('Sparse arithmetic:',cases,'signed cases, all shift boundaries on 15 representatives')

def compare():
    for sign in (-1,1):
        a=Reader(16,bench(sign=sign,n=32,r=1))
        h=sparse.Host(a)
        r=a.r
        b=r.base()
        d=r.mesh(b)
        for s in (-1,1):
            density=r.density(b,d,s)
            proxy=h.r.density(b,d,s)
            for x,y in product((0,d),(-1,0,1)):
                assert (s*(x-proxy)>=s*(x-density)+y)==(y<=0)
        for f in (0,1,2):
            for j in (0,1,8,13,14,15):
                w=word(r,((1967<<r.N)-1,)*3,(j,)*3,((1<<r.T)-2,)*3,(f,)*3)
                compact=sparse.norm(sparse.flips(w))
                assert h.valid(compact)==r.valid(w)
                for i in range(3):
                    for positive in (0,1):
                        result=h.r.crop(compact,i,positive)
                        assert sparse.flips(result)==sparse.flips(r.crop(w,i,positive))
        assert h.valid(h.qubit()) and r.valid(sparse_to_int(h.qubit()))
    print('Sparse vs dense: dyadic threshold ties and neighbours, 36 letters, 216 crops, both Q windows')

def sparse_to_int(x):
    return sum((1 if i&1 else -1)<<v for i,v in enumerate(sparse.flips(x)))

def full():
    for name in ('U+','U-','R8'):
        a=query.reader(name)
        h=sparse.Host(a)
        r=h.r
        term=h.parse('terminal')
        w=h.idle()
        assert h.valid(term) and h.valid(w)
        assert not h.valid(0) and not h.valid(term^2)
        for i in range(3):
            z=w+sparse.left(1,5+i*(r.T+4))
            assert h.valid(z) and r.bond(i,w,z)
            assert not r.bond(i,w,term) and not r.bond(i,w,w)
        assert h.valid(h.qubit())
        assert energy.row_terms(r,h.qubit(),2,True)[0]==('X',(((0,0,0),0),((0,1,0),0)))
        e=energy.translate(r,lambda *p:term,name.rstrip('+-'),25)
        assert e['enabled'] and not e['J_mismatch'] and e['K']==(1,0)
        if name=='R8':
            assert h.valid(h.uniform(2))
            assert len(energy.site(r,h.uniform(2),'R8')['F_plus_twice_Hc'])==3
    print('Full scale: U+/R+, U-/R-, R8 symbolic alphabet, 9 advancing overlaps, CSS, energy and invalid words')

def run():
    arithmetic()
    compare()
    full()
if __name__=='__main__': run()

