"""Host accelerator. Exact two's-complement strings by transition positions.
Used for physical letters with compressible fields. Never part of the ROM.
"""
import ast
import operator
from pathlib import Path
from types import SimpleNamespace
import machine
import model
from functools import lru_cache

SMALL=20000
LIMIT=120000
def flips(n):
    if isinstance(n,Run): return n.f
    if not isinstance(n,int): raise TypeError(type(n))
    v=n^(n<<1)
    out=[]
    while v:
        out.append((v&-v).bit_length()-1)
        v&=v-1
    return tuple(out)

def norm(a):
    if not a: return 0
    if len(a)>LIMIT: raise OverflowError('run budget')
    if a[-1]<=SMALL:
        v=0
        for i in a: v^=-1<<i
        return v
    return Run(a)

def left(x,n):
    if not x: return 0
    if n<0: raise ValueError('negative shift')
    if isinstance(x,int) and n+x.bit_length()<=SMALL: return x<<n
    return norm(tuple(i+n for i in flips(x)))

def right(x,n):
    if n<0: raise ValueError('negative shift')
    return x>>n

def combine(a,b,op):
    # Carry after one bit of a constant interval is already stationary.
    seq=flips(a)
    other=flips(b)
    events=sorted(set(seq)|set(other))
    if not events: return 0
    events.append(events[-1]+2)
    ix=iy=x=y=carry=prev=0
    out=[]
    for i,j in zip(events,events[1:]):
        if ix<len(seq) and i==seq[ix]: ix+=1; x^=1
        if iy<len(other) and i==other[iy]: iy+=1; y^=1
        s=op(x,y)+carry
        v=s&1
        if v!=prev: out.append(i)
        prev=v
        carry=s>>1
        if j-i>1:
            v=(op(x,y)+carry)&1
            if v!=prev: out.append(i+1)
            prev=v
    return norm(tuple(out))

class Run:
    __slots__=('f',)
    def __init__(self,f): self.f=f
    def __repr__(self): return 'changes('+','.join(map(str,self.f))+')'
    def __hash__(self): return hash(self.f)
    def __eq__(self,b):
        return isinstance(b,Run) and self.f==b.f
    def __lt__(self,b):
        if b==0: return bool(len(self.f)&1)
        return (self-b)<0
    def __le__(self,b): return self==b or self<b
    def __ge__(self,b): return not self<b
    def __gt__(self,b): return not self<=b
    def __lshift__(self,n): return left(self,n)
    def __rshift__(self,n):
        from bisect import bisect_right
        i=bisect_right(self.f,n)
        return norm((0,)*(i%2)+tuple(t-n for t in self.f[i:]))
    def __add__(self,y): return combine(self,y,operator.add)
    __radd__=__add__
    def __and__(self,y): return combine(self,y,operator.and_)
    __rand__=__and__
    def __or__(self,y): return combine(self,y,operator.or_)
    __ror__=__or__
    def __xor__(self,y): return combine(self,y,operator.xor)
    __rxor__=__xor__
    def __invert__(self):
        return norm(self.f[1:] if self.f[0]==0 else (0,)+self.f)
    def __neg__(self): return ~self+1
    def __sub__(self,y):
        if not isinstance(y,(int,Run)): return NotImplemented
        return self+(-y)
    def __rsub__(self,y): return (-self)+y
    def __mod__(self,y):
        return sum(pow(2,i,y)*(1 if j&1 else -1) for j,i in enumerate(self.f))%y
    def __mul__(self,y):
        a,b=self,y
        if len(flips(a))<len(flips(b)): a,b=b,a
        if len(flips(a))*len(flips(b))>2000000: raise OverflowError('sparse product')
        v=0
        for i,p in enumerate(flips(b)):
            term=left(a,p)
            v=v+term if i&1 else v-term
        return v
    __rmul__=__mul__

class Shift(ast.NodeTransformer):
    def visit_BinOp(self,a):
        self.generic_visit(a)
        if isinstance(a.op,(ast.LShift,ast.RShift)):
            name='_left' if isinstance(a.op,ast.LShift) else '_right'
            return ast.copy_location(ast.Call(ast.Name(name,ast.Load()),[a.left,a.right],[]),a)
        return a

def load(code,file,env):
    tree=ast.fix_missing_locations(Shift().visit(ast.parse(code)))
    env.update(_left=left,_right=right)
    exec(compile(tree,file,'exec'),env)

class Inequality:
    # sign*(offset - floor(numerator/denominator))
    def __init__(self,n,d,x=0,s=1): self.n,self.d,self.x,self.s=n,d,x,s
    def __rsub__(self,x): return Inequality(self.n,self.d,x-self.x)
    def __rmul__(self,s): return Inequality(self.n,self.d,self.x,s)
    def __ge__(self,y):
        if self.s>0: return self.n < (self.x-y+1)*self.d
        return self.n >= (self.x+y)*self.d

class Host:
    """Sparse physical filter. Fast depth counts needing dense isqrt and
    arbitrary nonempty E patches can still require the clocked program.
    """
    def __init__(self,reader):
        self.reader=reader
        p=dict(reader.params)
        load(model.SOURCE,'rules.py',p)
        env=dict(__name__='ap_host')
        load(Path(machine.ap.__file__).read_text(encoding='utf8'),'ap.py',env)
        env.update(nz=lambda x:int(x!=0),lt=lambda x,y:int(x<y),
                   eq=lambda x,y:int(x==y),pick=lambda c,x,y=0:x if c else y)
        self.ap=SimpleNamespace(**env)
        n=p['N']
        self.geom=SimpleNamespace(n=n,d=3,m=left(1,n),D=left(1,n//4),s=n**4)
        assert reader.graph().last.bit_length()+reader.c.e+machine.FRAME+10<SMALL
        def density(b,d,s):
            a=0
            for i in range(13): a=a*b*b+p['get'](p['CATALAN'],i,20)
            return Inequality(left(a,288+p['H']+p['U']+n+p['T']+4),p['DEN'],17*s)
        def root(x):
            if type(x)==int: return reader.r.root(x)
            raise OverflowError('dense square root, query clocked graph instead')
        def box(height):
            if type(height)==int: return height//1967
            # Only comparisons to multiples of the final list length
            # and their immediate neighbours are requested.
            base=left((height>>(n-30))//1967,n-30)
            end=base+left(1,n-30)
            if height<(base+1)*1967: return base
            if height>=(end-1)*1967: return end-1
            return base+1
        p.update(raw=self.raw,density=density,root=root,height_box=box)
        self.r=SimpleNamespace(**p)
        self.r.sparse_cost=self.cost
    def raw(self,vis,a,b,d):
        g=self.reader.graph(vis)
        class Numeric:
            def decode(self,i):
                if isinstance(i,Run): return (0,0,0,i&511,0,0,0,2)
                return g.decode(i)
            def edge(self,i,j,x,y):
                return 0 if isinstance(i,Run) or isinstance(j,Run) else g.edge(i,j,x,y)
            def out(self,f,i): return g.out(f,i)
        p=self.geom
        n=p.n
        def site(x):
            return self.ap.Site(p,Numeric(),[self.r.low(x,n),self.r.low(x>>n,n),
                                  self.r.low(x>>(2*n),n+11),x>>(3*n+11)])
        s=site(a)
        if d==4: return s.ok
        t=site(b)
        if d<2: return self.ap.horizontal(s,t,d,p)
        return self.ap.vertical(s,t,p,d==3)
    @lru_cache(64)
    def valid(self,word):
        r=self.r
        if word<0: return False
        if word&1: return bool(r.terminal_ok(word))
        data=word>>(r.START+1)
        if not r.chart_ok(r.low(word>>1,r.START),data): return False
        while data:
            size=r.extent(data)
            if r.e_field(r.low(data,size)>>r.A):
                return self.css_patch(word)
            data=data>>size
        # Empty E everywhere makes exactly one fresh qubit per site.
        return True
    def uniform(self,value):
        r=self.r
        v=1
        for j in range(3*r.SIDE):
            v+=left(value,1+j*r.AX)
        return v
    def idle(self,offset=16):
        r=self.r
        return sum(left(8+16*offset,1+i*(r.T+4)) for i in range(3))
    def qubit(self):
        r=self.r
        q=r.record(r.MID<<14,2,0)
        x=left(16384*17**3,r.N-30)+1
        z=x*1967+30
        vis=r.make_visible(q,0,0,0)
        raw=x+left(x,r.N)+left(z,2*r.N)+left(vis,r.A)
        return self.idle()+left(raw,r.START+1)
    def parse(self,s):
        if s=='terminal': return self.uniform(int(self.r.SIGN>0))
        if s=='idle': return self.idle()
        if s=='qubit': return self.qubit()
        if s.startswith('positions='):
            return sum(left(1,int(i)) for i in s[10:].split(','))
        if s.startswith('uniform='): return self.uniform(int(s[8:],0))
        return int(s,0)

    def cost(self,word):
        # Same R8 entry with the H_c term left factored, avoiding the
        # sometimes dense depth-64 conversion of a terminal command.
        r=self.r
        out={}
        if word&1:
            triple=r.terminal_center(word)
            fields=[r.get(triple,i,r.AX) for i in range(3)]
            types=[v&1 for v in fields]
            slow=1
            terms=[]
            for i,v in enumerate(fields):
                if v&2:
                    terms.append(dict(axis=i,type_A=types[i],other_As=sum(types)-types[i],
                                      delta_numerator=r.low(v>>2,r.P)-(v>>(r.P+2))))
            if terms: out['F_plus_twice_Hc']=terms
        else:
            t=r.basic_at(word,r.MID)
            types=[(t>>i)&1 for i in range(3)]
            cmd=r.low(t>>15,r.CMD)
            slow=cmd&3
            if cmd>>2: out['F_plus_twice_fast_label']=cmd>>2
        return dict(out,F=(sum(types),-3),K=(int(slow==1),int(slow==2)))

    def css_patch(self,word):
        """Compress constant runs to length five. Every radius-two
        neighborhood, including every truncated one, still occurs."""
        from itertools import product
        from reference import material as dm
        r=self.r
        data=word>>(r.START+1)
        start=r.low(word>>1,r.START)
        raw=r.low(data,r.extent(data))
        axes=[]
        for i in range(3):
            h=r.header_axis(start,i)
            width=r.axial(raw,i,h&15,h>>4)>>2
            reset=width-(h>>4)
            # Retain the actual members and a representative for each
            # equivalence class of capped left/right distances.
            cuts={0,r.SIDE}
            for boundary in (-(h>>4),reset):
                for d in range(-2,3):
                    if 0<boundary+d<r.SIDE: cuts.add(boundary+d)
            cuts=sorted(cuts)
            axes.append([x-r.R for x,y in zip(cuts,cuts[1:]) for _ in range(min(5,y-x))])
        @lru_cache(None)
        def compute(x,y,z):
            p=r.position(x,y,z)
            v=r.basic_at(word,p)
            if v<0: return None
            site=v>>(15+r.CMD)
            cells=[]
            while site:
                q=r.row(site)
                refs=[]
                rem=q>>2
                while rem:
                    a=(rem&1048575)-1
                    pos=r.MID+r.displacement(a>>14)
                    refs.append((tuple(r.coord(pos,j) for j in range(3)),a&16383))
                    rem=rem>>20
                cells.append((' XQZ'[q&3],tuple(refs)))
                site=site>>r.REC
            return tuple(cells)
        patch={}
        for p in product(*(range(len(axis)) for axis in axes)):
            cells=compute(*(axis[i] for axis,i in zip(axes,p)))
            if cells is None: return False
            patch[p]=cells
        return dm.css(patch)

