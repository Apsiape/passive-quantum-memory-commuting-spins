"""Exact finite word circuit for the overlap substitution. Standard library.
A basic symbol is (primary, X, Y, Z). A wire word is a small integer, a
nonempty tuple of primary symbols, or a header. The sorts are disjoint.
The supplied primary layer contains no wires. Addresses start at zero.
"""
from itertools import product
from pathlib import Path
import runpy

OPS = ("zero","next","eq","and","implies","bit","join","single","patch",
       "output","header","select","site","edge0","edge1","edge2")

def cube(r):
    return tuple(product(range(-r,r+1), repeat=3))

def advance(u,i):
    return tuple(x+(j==i) for j,x in enumerate(u))

def number(tests):
    out=0
    for x in tests:
        out=2*out+int(bool(x))
    return out

def tup(w,k):
    return type(w) is tuple and len(w)==k

class Values:
    def __init__(self,w,p):
        self.words,self.prim=w,p
    def __len__(self):
        return len(self.words)
    def __getitem__(self,i):
        if type(i) is slice: return [self[j] for j in range(*i.indices(len(self)))]
        value=self.words[i]
        return self.prim[value] if type(value) is slice else value

class Circuit:
    def __init__(self,r,layer):
        self.r,self.layer=r,layer
        self.sites=cube(r)
        self.N=len(self.sites)
        self.base={v:4*i for i,v in enumerate(self.sites)}
        self.faces=[set() for i in range(3)]
        self.overlaps=[[] for i in range(3)]
        self.gates=[]
        self.prefix=set()
        def add(name,a=0,b=0):
            self.gates.append((name,a,b))
            return 4*self.N+len(self.gates)-1
        def bits(*xs):
            out=const[0]
            for x in xs:
                out=add("bit",out,x)
            return out
        const=[add("zero")]
        for op in OPS:
            const.append(add("next",const[-1]))
        ok=const[1]
        def require(w):
            nonlocal ok
            ok=add("and",ok,w)
        patch=0
        for u,p in self.base.items():
            require(add("single",p))
            if p:
                patch=add("join",patch,p)
                self.prefix.add(patch)
            x,y,z=p+1,p+2,p+3
            a=add("select",p)
            for i,name in enumerate(OPS,1):
                live=add("eq",a,const[i])
                result=add(name,x,y)
                require(add("implies",live,add("eq",result,z)))
            flags=bits(*(add("eq",v,const[0]) for v in (x,y,z)),
                       add("eq",x,y),add("eq",y,z),add("eq",z,x),
                       add("eq",x,const[1]),add("eq",x,add("header",p)))
            require(add("site",p,flags))
            for i in range(3):
                v=advance(u,i)
                if v not in self.base:
                    continue
                q=self.base[v]
                # Left patch at v, right patch at u.
                self.overlaps[i].append((v,u))
                self.faces[i].update((q+k,p+k) for k in range(4))
                j,k=(i+1)%3,(i+2)%3
                f=bits(add("eq",p+1+j,q+1+j),add("eq",p+1+k,q+1+k),
                       add("eq",p+1+j,q+1+k))
                require(add("edge"+str(i),add("join",p,q),f))
        require(add("patch",patch))
        self.out=add("output",patch)
        self.accept=ok
        self.size=4*self.N+len(self.gates)
        assert self.size<=layer.b
        self.ops={name:i for i,name in enumerate(OPS,1)}

    def tag(self,p):
        if p.active:
            x,y,z=p.offset
            if 4*self.N<=z<self.size:
                op,a,b=self.gates[z-4*self.N]
                if (x,y)==(a,b): return self.ops[op]
        return 0

    def local(self,p,flags):
        a,b,c,d,e,f,g,h=((flags>>i)&1 for i in range(7,-1,-1))
        if not p.active:
            return bool(a and b and c)
        x,y,z=p.offset
        return all(v<self.size or t for v,t in zip((x,y,z),(a,b,c))) and (
            (x!=y or d) and (y!=z or e) and (z!=x or f)
            and (x!=self.accept or g) and (x!=self.out or h))

    def edge(self,i,p,q,flags):
        if not p.active:
            return True
        if p.offset[i]+1<p.length[i]:
            return flags&6==6
        j,k=(i+1)%3,(i+2)%3
        return (p.offset[j],q.offset[k]) not in self.faces[i] or flags&1

    def op(self,name,a,b):
        """Every table is total, including on inputs to inactive alternatives."""
        if name=="zero": return 0
        if name=="next": return (a+1)%256 if type(a) is int else 0
        if name=="eq": return int(a==b)
        if name=="and": return int(a==b==1)
        if name=="implies": return int(a!=1 or b==1)
        if name=="bit": return (2*a+int(b==1))%256 if type(a) is int else 0
        if name=="join":
            return a+b if type(a) is type(b) is tuple and len(a)+len(b)<=self.N else 0
        if name=="single": return int(tup(a,1))
        if name=="patch": return int(tup(a,self.N) and self.layer.valid(dict(zip(self.sites,a))))
        if name=="output": return self.layer.output(dict(zip(self.sites,a))) if tup(a,self.N) else 0
        if name=="header": return a[0].header if tup(a,1) and a[0].active else 0
        if name=="select": return self.tag(a[0]) if tup(a,1) else 0
        if name=="site": return int(tup(a,1) and type(b) is int and self.local(a[0],b))
        if name.startswith("edge"):
            return int(tup(a,2) and type(b) is int and bool(self.edge(int(name[-1]),*a,b)))
        raise ValueError(name)

    def evaluate(self,inputs):
        w=list(inputs)
        assert len(w)==4*self.N
        # Only the concatenation chain building the primary patch has growing
        # arguments. Keep a shared prefix view in this chain. A word exported
        # to any other operation or to the grid is always an ordinary tuple.
        src=w[::4]
        if all(tup(s,1) for s in src):
            prim=tuple(s[0] for s in src)
            last,following=0,4
            for name,a,b in self.gates:
                if len(w) in self.prefix:
                    assert a==last and b==following and name=="join"
                    last,following=len(w),following+4
                    w.append(slice(0,1+b//4))
                else:
                    l=prim[w[a]] if type(w[a]) is slice else w[a]
                    r=prim[w[b]] if type(w[b]) is slice else w[b]
                    w.append(self.op(name,l,r))
            return Values(w,prim)
        for name,a,b in self.gates:
            w.append(self.op(name,w[a],w[b]))
        return w

    def wire_test(self,p,x,y,z):
        f=number((x==0,y==0,z==0,x==y,y==z,z==x,x==1,x==p.header))
        t=self.tag(p)
        return bool(self.local(p,f) and (not t or z==self.op(OPS[t-1],x,y)))

    def bond_test(self,i,a,b):
        j,k=(i+1)%3+1,(i+2)%3+1
        return bool(self.edge(i,a[0],b[0],number((a[j]==b[j],a[k]==b[k],a[j]==b[k]))))

    def legal(self,A):
        """Direct alphabet filter, without invoking the verification circuit."""
        if set(A)!=set(self.sites) or not self.layer.valid({u:v[0] for u,v in A.items()}):
            return False
        for u,v in A.items():
            if not self.wire_test(*v): return False
            for i in range(3):
                t=advance(u,i)
                if t in A and not self.bond_test(i,v,A[t]): return False
        return True

    def inputs(self,A):
        return [w for u in self.sites for p,x,y,z in [A[u]] for w in ((p,),x,y,z)]

    def block(self,A):
        """Return a random-access basic child block, including all auxiliary fields."""
        w=self.evaluate(self.inputs(A))
        if w[self.accept]!=1: raise ValueError("illegal parent")
        H=w[self.out]
        def fields(offset):
            return tuple(w[i] if i<self.size else 0 for i in offset)
        def child(offset):
            return (self.layer.child(H,offset),*fields(offset))
        child.fields=fields
        return child

    def inverse(self,block):
        """On a complete locally legal active block in offset coordinates."""
        if hasattr(block,"fields"):
            w=[block.fields((i,0,0))[0] for i in range(4*self.N)]
        else:
            w=[block((i,0,0))[1] for i in range(4*self.N)]
        return {u:(w[p][0],*w[p+1:p+4]) for u,p in self.base.items()}

    def match(self,i,A,B):
        return all(A[u]==B[v] for u,v in self.overlaps[i])

    def words(self):
        yield from range(256)
        yield from self.layer.headers()
        for i in range(1,self.N+1):
            yield from power(self.layer.primaries,i)

    def basic(self):
        for p in self.layer.primaries():
            if not p.active:
                yield (p,0,0,0)
            else:
                for v in power(self.words,3):
                    if self.wire_test(p,*v): yield (p,*v)

    def letters(self):
        for v in power(self.basic,self.N):
            A=dict(zip(self.sites,v))
            if self.legal(A): yield A

def power(factory,k):
    """Finite Cartesian power without first materializing its alphabet."""
    v=[]
    streams=[iter(factory())]
    while streams:
        x=next(streams[-1],None)
        if x is None:
            streams.pop()
            if v: v.pop()
        elif len(v)+1==k:
            yield (*v,x)
        else:
            v.append(x)
            streams.append(iter(factory()))

def physical(r,n):
    rules=runpy.run_path(str(Path(__file__).with_name("material.py")))
    return Circuit(r,rules["Layer"](n))

if __name__=="__main__":
    class Scale:
        b=1<<24
    for r in (1,2,3):
        c=Circuit(r,Scale())
        print(r,c.N,c.size,c.accept,c.out,[len(face) for face in c.faces])
