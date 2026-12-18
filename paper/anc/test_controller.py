"""Exact checks on finite reductions. Use python -I -B test_controller.py."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from controller import *
from math import prod
if not __debug__: raise RuntimeError("enable assertions")

def machine(accept):
    t={(q,0):(q,0,0) for q in ('start','done')}
    if accept:
        t['start',0]=('done',0,0)
    return list(tiles((0,),('start','done'),'start',0,t))

def pictures(table,m,n):
    by={}
    for t in table:
        by.setdefault((t[0],t[2]),[]).append(t)
    a=[]
    def extend(i):
        if i==m*n:
            yield tuple(a)
            return
        x,y=i%m,i//m
        west=a[-1][1] if x else None
        south=a[i-m][3] if y else None
        for t in by.get((west,south),()):
            if ((t[1] is None)!=(x==m-1) or (t[3] is None)!=(y==n-1)
                    or (t[0] is None)!=(x==0) or (t[2] is None)!=(y==0)):
                continue
            a.append(t)
            yield from extend(i+1)
            a.pop()
    return list(extend(0))

def test_tiles():
    for accept in (False,True):
        T=machine(accept)
        assert len(T)==len(set(T))
        for m,n in product(range(1,5),repeat=2):
            assert len(pictures(T,m,n))==int(accept and min(m,n)>=3)
        for idx,tile in enumerate(T):
            for vals in product((-1,1),repeat=6):
                spin,z=vals[-2:]
                got=controller(T,idx,spin,z,lambda i,c:vals[i])
                want=z if tile[4] and spin==1 else prod(a for a,c in zip(vals,tile[:4]) if c)
                assert got==-want
        for i in range(len(T),alphabet_size(T)):
            for s,p in product((-1,1),repeat=2):
                assert controller(T,i,s,p,None)==-p
        D=alphabet_size(T)
        for i in range(D,D+31):
            for s,p in product((-1,1),repeat=2):
                assert controller(T,i,s,p,None,D+31)==-p
        for i in (-1,D+31):
            try: controller(T,i,1,1,None,D+31)
            except AssertionError: pass
            else: raise AssertionError("invalid controller index")
        try: alphabet_size(T,D-1)
        except ValueError: pass
        else: raise AssertionError("insufficient padding")
    # Bond averages depend only on equality and the blank status.
    for a,b in product(range(3),repeat=2):
        assert sum((1,x,y)[a]*(1,x,y)[b] for x,y in product((-1,1),repeat=2))==4*(a==b)
    return len(T)

def test_switch(rule):
    for q,d in ((1,1),(2,1),(1,2),(2,2)):
        vectors=list(product((-1,1),repeat=q*d))
        for table in product((0,1),repeat=1<<q):
            for v,w in product(vectors,repeat=2):
                assert bond(v,w,3)==3*sum(x!=y for x,y in zip(v,w))
                pos=0
                for i in reversed(range(q)):
                    pos=2*pos+int(sum(v[d*i:d*(i+1)])==-d)
                for kind,on in product(('X','Z'),(False,True)):
                    x=rule(on,kind,(1,),[v,w],d,table,6)
                    if not on: assert x==(0,0,None,None,())
                    elif w!=v: assert x==(6,0,None,None,())
                    else: assert x==(3,-3,'B' if kind=='Z' and not table[pos] else 'A',kind,(1,))
    table=machine(True)
    src={'F':(3,0),'K':(1,0),'J_mismatch':2,
         'J_rows':(('Z',(((1,1,0),3),)),('X',(((0,0,0),0),)))}
    for mixed in (False,True):
        scalar,rows=local_terms([table],1,(1,0),lambda p:(1 if mixed and p==(0,1,0) else -1,),
                             [len(table)],[1],[None],3,6,(0,5,7,src))
        assert scalar==33+3*int(mixed)
        assert rows[0][2]==(None if mixed else 'B') and rows[1][2]=='A'

    D=alphabet_size(table)
    scalar,_=local_terms([table,table],2,(0,0,0,1),lambda p:(-1,1,1,1),
                         [D,D,D+8,D+7],[1,1,-1,1],[None]*4,3,6,(0,5,7,src),[D+1,D+9])
    assert scalar==32
    try:
        local_terms([table,table],2,(0,0,0,1),lambda p:(-1,1,1,1),
                    [D,D,D+8,D+7],[1,1,-1,1],[None]*4,3,6,(0,5,7,src),[D+1,D+8])
    except AssertionError: pass
    else: raise AssertionError("ignored the per-machine size")

def test_fields():
    R,b=1,128
    for a in range(3):
        S={0}
        for k in (1,2):
            S={(b*(x-u[a])+4*j+(a+1 if k>1 else 0))%b**k
               for j,u in enumerate(product(range(-R,R+1),repeat=3)) for x in S}
            assert len(S)==27**k
            assert S=={x for x in range(b**k) if tuned_address(x,a,k,b,R)}
        for sig in product((0,1),repeat=3):
            assert sum(tuned_cost((x,x,x),sig,1,b,R,True) for x in range(b))==0
    ref=(1,2,3,3)
    assert all(sum(interval_cost(ref,i,a) for i in range(4))==0 for a in range(5))
    # Each neighbour forbids at most one of the seven letters, or none.
    for choices in product(range(8),repeat=6):
        forbidden=set(choices)
        out=disable({0:range(1,7)},{0:0},[0],dict(enumerate(choices,1)),range(7),
                    lambda x,c,y,e:c==e)
        assert out[0]==min(set(range(7))-forbidden)
    # All possible places of a modified point in the radius-ten test cube.
    for p in product(range(-10,11),repeat=3):
        assert any(abs(x+d)<=10 for x in p for d in (-1,1))
    assert all(sum(abs(x)>10 for x in p)>0 for p in
               ((11,10,10),(10,11,10),(10,10,11)))

def run():
    n=test_tiles()
    test_switch(switch)
    def broken(*args):
        c,a,b,k,t=switch(*args)
        return c,a,'A' if b=='B' else b,k,t
    try: test_switch(broken)
    except AssertionError: pass
    else: raise AssertionError("failed to reject inactive Z on A")
    test_fields()
    print("PASS controller, per-machine padding, switch and fields;",n,"accepting-machine tiles; broken routing rejected")

if __name__=='__main__': run()

