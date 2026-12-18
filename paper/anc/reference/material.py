"""Primary alphabet, CSS substitution and controlled energy entries.
Finite specification, not a feasible full-scale enumeration. Slots are
zero-based in one common list. A check lists relative qubit addresses.
Wire fields never occur in a header. Use planes.physical(r,n) via runpy.
"""
from itertools import combinations, product
from collections import defaultdict, Counter
from dataclasses import dataclass
from pathlib import Path
import runpy
power=runpy.run_path(str(Path(__file__).with_name("planes.py")))["power"]

O=(0,0,0)
SLOTS=1<<14
K=1<<30
AX=range(3)
def box(r):
    return product(range(-r,r+1),repeat=3)
def step(i,j=1):
    return tuple(j*int(i==a) for a in AX)
def plus(x,y):
    return tuple(a+b for a,b in zip(x,y))
def minus(x,y):
    return tuple(a-b for a,b in zip(x,y))

# a = 0, T(i,r) = 1+9i+r, C(i) = 1+9i+8
def length(n,t):
    return (1<<n)+int(t>0 and (t-1)%9!=8)

def at(n,t,j):
    if not 0<=j<length(n,t): raise IndexError(j)
    if t==0: return 0
    i,r=divmod(t-1,9)
    if r==8: return 1+9*i
    d=1<<(((r+1)*i)//8-(r*i)//8)
    return 1+9*i+(r+1)%8 if j<d else 0

def colour(j,b):
    return 16 if j==b else j%16

# -1 is blank. Otherwise value = gamma**m.
def marker(m,u):
    if m<0: return -1
    if m==3: return 0 if u in (O,(1,0,0)) else -1
    return m+1 if u==O else -1

def descriptors():
    # Each incidence occurs once. All full-star tests are made by css().
    def rows():
        yield ("Q",())
        for t in "XZ":
            for w in range(13):
                for refs in combinations(product(box(1),range(SLOTS)),w):
                    yield t,refs
    yield ()
    for k in range(1,SLOTS+1):
        yield from power(rows,k)

def css(data):
    """Truncated incidence lists. Test full overlaps using the actual addresses."""
    adj=defaultdict(lambda:{"X":[],"Z":[]})
    for u,desc in data.items():
        if len(desc)>SLOTS: return False
        for j,(kind,row) in enumerate(desc):
            if kind=="Q":
                if row: return False
                continue
            if kind not in ("X","Z") or len(row)>12 or tuple(sorted(set(row)))!=row: return False
            for v,k in row:
                t=plus(u,v)
                if max(map(abs,v))>1 or not 0<=k<SLOTS: return False
                if t in data and (k>=len(data[t]) or data[t][k][0]!="Q"): return False
                adj[t,k][kind].append((u,j))
    pairs=Counter()
    for a in adj.values():
        if max(map(len,a.values()))>10: return False
        pairs.update(product(a["X"],a["Z"]))
    return all(v==2 for v in pairs.values())

def half(data,s,origin,residue,exchange=False,focus=None):
    """Literal carrier enumeration, restricted optionally to a query box.
    'focus' is a pair of inclusive triples. Keep slot order before trimming.
    All supplied parents are complete except that checks leaving data are dropped.
    """
    swap={"X":"Z","Z":"X","Q":"Q"} if exchange else {k:k for k in "XQZ"}
    cells={}
    for u,q in data.items():
        for i,(k,links) in enumerate(q):
            row=tuple((plus(u,v),j) for v,j in links)
            if all(pos in data for pos,j in row): cells[u,i]=(swap[k],row)
    up={c:{c} for c in cells}
    for c,(k,row) in cells.items():
        if k=="Z":
            for q in row: up[q].add(c)
    for c,(k,row) in cells.items():
        if k=="X":
            for q in row: up[c].update(up[q])
    starts={}
    for (u,i),(k,_) in cells.items():
        a="XQZ".index(k)*SLOTS+i
        for j in residue(u): a=17*a+j
        starts[u,i]=tuple(t+s*a for t in origin(u))
    fine=defaultdict(list)
    for c,(kind,_) in cells.items():
        start=[starts[d] for d in up[c]]
        pin=tuple([v[i] for v in start] for i in AX)
        dim={"X":2,"Q":1,"Z":0}[kind]
        for d in range(dim+1):
            for D in combinations(AX,d):
                ranges=[]
                for i in AX:
                    lo,hi=min(pin[i]),max(pin[i])+s-1-(i in D)
                    if focus:
                        lo=max(lo,focus[0][i]-1)
                        hi=min(hi,focus[1][i]+1)
                    ranges.append(range(lo,hi+1))
                for u in product(*ranges):
                    if sum(i not in D and any(t<=u[i]<t+s for t in pin[i])
                           for i in AX)<3-dim: continue
                    fine[u].append((c,D))
    indices={u:{cell:i for i,cell in enumerate(sorted(group))} for u,group in fine.items()}
    result={}
    for u,group in indices.items():
        if focus and not all(focus[0][i]<=u[i]<=focus[1][i] for i in AX): continue
        items=[]
        for c,D in group:
            kind,refs=cells[c]
            bits=[]
            def link(v,key,dirs=()):
                if (key,dirs) in indices.get(v,{}):
                    bits.append((minus(v,u),indices[v][key,dirs]))
            if kind=="X" and not D:
                t="X"
                for i in AX:
                    link(u,c,(i,))
                    link(minus(u,step(i)),c,(i,))
                for q in refs: link(u,q)
            elif kind=="X" and len(D)==2:
                t="Z"
                for i,j in (D,D[::-1]):
                    link(u,c,(i,))
                    link(plus(u,step(j)),c,(i,))
            elif kind=="Q" and D:
                t="Z"
                link(u,c)
                link(plus(u,step(D[0])),c)
                for x,(name,row) in cells.items():
                    if name=="X" and c in row: link(u,x,D)
            elif kind=="Z":
                t="Z"
                for q in refs: link(u,q)
            else:
                t="Q"
            items.append((swap[t],tuple(sorted(bits))))
        result[u]=tuple(items)
    return result

@dataclass(frozen=True)
class Header:
    active:bool
    mark:int
    types:tuple
    patch:tuple       # lexicographic (types, residues, descriptor), or empty

@dataclass(frozen=True)
class Primary:
    types:tuple
    mark:int=0
    offset:tuple=()
    length:tuple=()
    cells:tuple=()
    header:object=0
    @property
    def active(self):
        return bool(self.offset)

class Layer:
    def __init__(self,n,radius=12):
        assert n>=62 and n%2==0
        self.n=n
        self.radius=radius
        self.b=1<<n
        self.h=1<<(n//2)
        self.s=self.h//K
        self.letters=range(1+72*n)

    def triples(self):
        return product(self.letters,repeat=3)

    def headers(self):
        def entry():
            for t in self.triples():
                for c in product(range(17),repeat=3):
                    for q in descriptors(): yield t,c,q
        for t in self.triples():
            yield Header(False,0,t,())
            for m in range(-1,4):
                for a in power(entry,(2*self.radius+1)**3):
                    yield Header(True,m,t,a)

    def primaries(self):
        for t in self.triples(): yield Primary(t)
        for H in self.headers():
            xs,ys,zs=(range(length(self.n,t)) for t in H.types)
            for x in xs:
                for y in ys:
                    for z in zs:
                        try: p=self.child(H,(x,y,z))
                        except (ValueError,IndexError,KeyError): continue
                        yield p

    def output(self,a):
        """Opcode 10. Both modes require a uniform lookup cube, even on auxiliary lists."""
        p=a[O]
        if any(u not in a or a[u].active!=p.active for u in box(self.radius)): return 0
        if not p.active: return Header(False,0,p.types,())
        return Header(True,p.mark,p.types,tuple(
            (a[u].types,tuple(colour(x,self.b) for x in a[u].offset),a[u].cells)
            for u in box(self.radius)))

    def quantum(self,H,v):
        if not H.active: return ()
        r=self.radius
        a=dict(zip(box(r),H.patch))
        if a[O][0]!=H.types: raise ValueError
        if not css({u:q for u,(_,_,q) in a.items()}): raise ValueError
        for u,(t,c,q) in a.items():
            for i in AX:
                w=plus(u,step(i))
                if w in a and any((t[j],c[j])!=(a[w][0][j],a[w][1][j])
                                  for j in AX if j!=i): raise ValueError
        h=self.h
        centre=tuple(min(x//h,h-1) for x in v)
        lo=minus(centre,(6,)*3)
        hi=plus(centre,(6,)*3)
        mid=half({u:q for u,(_,_,q) in a.items()},self.s,
                 lambda u:tuple(h*x for x in u),lambda u:a[u][1],focus=(lo,hi))
        # Missing empty sites in the intermediate dictionary are empty slots.
        if not css(mid): raise ValueError
        def origin(u):
            def start(i,x):
                z,d=divmod(x,h)
                def ell(k): return length(self.n,a[step(i,k)][0][i])
                return d*h+(sum(ell(k) for k in range(z)) if z>=0
                            else -sum(ell(k) for k in range(z,0)))
            return tuple(start(i,x) for i,x in enumerate(u))
        return half(mid,self.s,origin,lambda u:tuple(x%16 for x in u),True,(v,v)).get(v,())

    def child(self,H,v):
        sizes=tuple(length(self.n,t) for t in H.types)
        types=tuple(at(self.n,t,i) for t,i in zip(H.types,v))
        q=self.quantum(H,v)
        if v==tuple(x//2 for x in sizes): q=q+(("Q",()),)
        if not css({O:q}): raise ValueError
        return Primary(types,marker(H.mark,v),v,sizes,q,H)

    def valid(self,a):
        for u,p in a.items():
            if p.active:
                try:
                    if p!=self.child(p.header,p.offset): return False
                except (ValueError,KeyError,IndexError): return False
            elif p!=Primary(p.types): return False
            for i in AX:
                w=plus(u,step(i))
                if w not in a: continue
                q=a[w]
                if p.active!=q.active: return False
                for j in AX:
                    if j==i: continue
                    if p.types[j]!=q.types[j]: return False
                    if p.active and (p.offset[j],p.length[j])!=(q.offset[j],q.length[j]): return False
                if p.active:
                    if q.offset[i]!=(p.offset[i]+1)%p.length[i]: return False
                    if q.offset[i] and q.header!=p.header: return False
        return css({u:p.cells for u,p in a.items()})

    def energy(self,C,letters,D):
        """Local translate. Return coefficients of J, A0/b^2, and -f*[0].
        Entries are symbolic, never rounded. Row tuples index (I-Pauli)/2.
        'letters' maps relative sites in the D-box to admissible letters.
        """
        def matching(d):
            return all(C.match(i,letters[u],letters[plus(u,step(i))])
                       for u in box(d) for i in AX if u[i]<d)
        loss=sum(not C.match(i,letters[O],letters[step(i)]) for i in AX)
        p=letters[O][O][0]
        rows=[]
        if matching(10):
            rows.extend((k,v) for k,v in p.cells if k!="Q")
            rows.extend(("Z",((O,j),)) for j in range(SLOTS)
                        if j>=len(p.cells) or p.cells[j][0]!="Q")
        index=tuple(tuple(letters[u][w] for w in C.sites) for u in box(D)) if matching(D) else None
        return loss,tuple(rows),p.mark,index
