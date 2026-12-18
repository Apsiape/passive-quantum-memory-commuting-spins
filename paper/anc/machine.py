"""Self-describing clocked AP graph. All positions and counts are integers.
One frame is a bit-sliced AP straight-line circuit evaluating ONE instruction
of the reader. The graph's own decoder below is also compiled into that reader.
"""
import ast
from types import SimpleNamespace
import ap
from ap import bits, pick, eq, lt, nz, V

FRAME = 18                       # log2 slices per frame (words)
CODE = 1 << 27                    # bytecode start in bits
SLOT = 512                        # bits per instruction
REG = 24
IMM = SLOT - 8 - 3*REG

def scale_layout(k):
    """Select a single growing layout at process startup, before compilation."""
    global FRAME, CODE, SLOT, REG, IMM
    if k < 64:
        raise ValueError('use k >= 64')
    FRAME, CODE, REG = k, 1 << k, k
    SLOT = 1 << (8 + 12*k - 1).bit_length()
    IMM = SLOT - 8 - 3*REG

OPS = 'halt literal move rom add sub and or xor left right eq lt branch jump indirect'.split()
(HALT, LIT, MOV, ROM, ADD, SUB, AND, OR, XOR, LEFT, RIGHT, EQ, LT, BZ, JMP, RET) = range(len(OPS))
BIN = {ast.Add:ADD, ast.Sub:SUB, ast.BitAnd:AND, ast.BitOr:OR,
       ast.BitXor:XOR, ast.LShift:LEFT, ast.RShift:RIGHT}
RAM, PC = 2, 3                    # 0 = zero, 1 = self
# Bytecode registers: 0 input, 1 acceptance, 2 visible, 3..8 ports.
def encode(op,d=0,a=0,b=0,imm=0):
    assert 0 <= op < len(OPS) and max(d,a,b)<1<<REG and min(d,a,b)>=0 and 0<=imm<1<<IMM
    return op | (d<<8) | (a<<(8+REG)) | (b<<(8+2*REG)) | (imm<<(8+3*REG))

def unpack(v):
    return v&255, *(bits(v,8+j*REG,REG) for j in range(3)), v>>(8+3*REG)

def cpu(k):
    # n = 2^k, external channels N=n^4, machine words W=n^3.
    e,w = 4*k,3*k
    c = object.__new__(ap.Program)
    c.e, c.N, c.d, c.n = e,1<<e,3,1<<k
    c.B=1<<max(7,(8+3*e-1).bit_length())
    c.hdr=(1+(8*len(ap.tables())+c.B-1)//c.B)*c.B
    c.ins,c.memo=[],{}
    c.emit(ap.ZERO)
    c.rom=c.emit(ap.SELF)
    mem=c.emit(ap.INPUT)
    pc=c.emit(ap.INPUT)
    assert (mem.i,pc.i)==(RAM,PC)
    mask=(c.word(1)<<(1<<w))-1
    def reg(i):
        return (mem>>(i<<w)) & mask
    ins=bits(c.rom,CODE+(pc<<(SLOT.bit_length()-1)),SLOT) if c.B>=1024 else (
        (c.rom>>(CODE+(pc<<(SLOT.bit_length()-1)))) & ((c.word(1)<<SLOT)-1))
    op,d,a,b,y=unpack(ins)
    x,z=reg(a),reg(b)
    r=reg(d)
    for j,v in enumerate((y,x,c.rom,x+z,x-z,x&z,x|z,x^z,x<<(z&((1<<w)-1)),
                          x>>(z&((1<<w)-1)),eq(x,z),bits(x-z,(1<<w)-1,1)),LIT):
        r=pick(eq(op,j),v,r)
    address=d<<w
    nextmem=(mem & ~(mask<<address)) | ((r&mask)<<address)
    nextpc=pick(eq(op,HALT),pc,pick(eq(op,RET),x,
                pick(eq(op,JMP)|(eq(op,BZ)&eq(x,0)),y,pc+1)))
    c.next=(c.emit(ap.COPY,nextmem.i).i,c.emit(ap.COPY,nextpc.i).i)
    # Fresh copies. Both vertex lines have the same imposed list.
    c.outputs=tuple(c.emit(ap.COPY,reg(i).i).i for i in range(1,9))
    assert len(c.ins)<1<<FRAME and c.hdr+c.B*len(c.ins)<=CODE
    return c

class Graph:
    """AP Graph with time, two latches, and per-cube visible lists.
    Identical formulas with numeric integers or bytecode expressions.
    """
    def __init__(self,c,k,rom,visible):
        self.c,self.k,self.rom,self.visible=c,k,rom,visible
        self.p=c
        self.last=(1<<(128*k))-1
    def decode(self,i):
        c=self.c
        t=i>>(9+c.e+FRAME)
        w=bits(i,9+c.e,FRAME)
        h=bits(i,9,c.e)
        v=i&511
        live=(1-lt(self.last,t)) & lt(w,len(c.ins))
        ins=bits(self.rom,c.hdr+pick(live,w)*c.B,c.B)
        op=ins&255
        a,b,d=[bits(ins,8+j*c.e,c.e) for j in range(3)]
        latch=(eq(w,RAM)|eq(w,PC))&nz(t)
        op=pick(latch,ap.COPY,op)
        left=eq(op,ap.SHL)
        shift=left|eq(op,ap.SHR)
        step=1<<pick(shift,d)
        j=pick(left,h-step,h+step)
        within=pick(left,1-lt(h,step),lt(j,c.N))
        def pin(time,index,r,site=3):
            return (((((time<<FRAME)+index)<<c.e)+r)<<9)+site
        con=pick(eq(v,0),ap.between(op,ap.INV,ap.COPY),
                 pick(eq(v,1),eq(op,ap.AND)|eq(op,ap.ADD)|(shift&within),
                      eq(v,2)&(shift|(eq(op,ap.ADD)&nz(h)))))
        prev=pick(eq(w,RAM),c.next[0],c.next[1])
        source=pick(eq(v,0),pick(latch,pin(t-1,prev,h),pin(t,a,h)),
                    pick(eq(v,1),pick(shift,pin(t,a,j),pin(t,b,h)),
                         pick(shift,pin(t,b,d),pin(t,w,h-1,4))))
        mask=bits(self.rom,c.B+8*(op*V+v),8)
        mask=pick(lt(v,3)&(1-con),2,mask)
        literal=pick(lt(h,c.B-8),bits(ins>>8,h,1))
        # A graph slice has N bits but the reader's shift distance is
        # reduced modulo W. Never let padding alias a low text/visible bit.
        fits=lt(h,1<<(3*self.k))
        truth=pick(eq(op,ap.SELF),fits&bits(self.rom,h,1),pick(eq(op,ap.LIT),literal))
        fixed=eq(op,ap.ZERO)|eq(op,ap.SELF)|eq(op,ap.LIT)
        fixed=fixed|(eq(op,ap.INPUT)&(eq(w,PC)|(1-lt(h,1<<(3*self.k)))))
        final=eq(t,self.last)
        accept=final&eq(w,c.outputs[0])&eq(h,0)
        output=final&eq(w,c.outputs[1])
        truth=pick(accept,1,pick(output,fits&bits(self.visible,h,1),truth))
        mask=pick(eq(v,3)&(fixed|accept|output),2-truth,mask)
        return live,w,h,v,op,con,source,pick(live,mask,2)
    def edge(self,i,j,di,dj):
        return ap.Graph.edge(self,i,j,di,dj)
    def out(self,face,i):
        s=0
        for a in range(6):
            s=pick(eq(face,a),self.c.outputs[2+a],s)
        return ((((self.last<<FRAME)+s)<<self.c.e)+i)*V+3

# Compiler from a straight Python integer subset. No heaps, calls are
# statically linked with one frame per procedure, no recursion. Globals are
# fixed parameters. Conditional expressions use real branches.
class Sym:
    def __init__(self,p,i):
        self.p,self.i=p,i
    def __bool__(self):
        raise TypeError('symbolic conditional')
    def f(self,op,a,b):
        return self.p.binary(op,a,b)
    def __invert__(self): return self.f(SUB,-1,self)
    def __neg__(self): return self.f(SUB,0,self)
for _j,_name in ((ADD,'add'),(SUB,'sub'),(AND,'and'),(OR,'or'),(XOR,'xor'),
                 (LEFT,'lshift'),(RIGHT,'rshift')):
    setattr(Sym,'__'+_name+'__',lambda s,t,j=_j:s.f(j,s,t))
    setattr(Sym,'__r'+_name+'__',lambda s,t,j=_j:s.f(j,t,s))
def _times(s,n):
    assert type(n)==int and n>=0
    return sum(s<<i for i in range(n.bit_length()) if n>>i&1)
Sym.__mul__=Sym.__rmul__=_times

def raw_primitive(c,k,rom,visible,a,b,axis,n=None):
    # x,y,z in n,n,n+11 low bits. Followed by the AP field word.
    n=n or 1<<k
    one=(rom&0)+1
    # Keep m,D as expressions even in the compiler.
    p=SimpleNamespace(n=n,d=3,m=one<<n,D=one<<(n//4),s=n**4)
    def parse(r):
        return [r&((one<<n)-1),(r>>n)&((one<<n)-1),
                (r>>(2*n))&((one<<(n+11))-1),r>>(3*n+11)]
    graph=Graph(c,k,rom,visible)
    s,t=ap.Site(p,graph,parse(a)),ap.Site(p,graph,parse(b))
    return pick(eq(axis,4),s.ok,pick(eq(axis,0),ap.horizontal(s,t,0,p),
                pick(eq(axis,1),ap.horizontal(s,t,1,p),
                pick(eq(axis,2),ap.vertical(s,t,p),ap.vertical(s,t,p,True)))))

class Compiler:
    def __init__(self,c,k,constants,src):
        self.c,self.k,self.N,self.constants=c,k,1<<(3*k),constants
        self.regs=9
        self.code=[]
        self.procs={a.name:a for a in ast.parse(src).body if isinstance(a,ast.FunctionDef)}
        self.addr,self.env,self.stack,self.links={},{},[],[]
        self.calls={}
        self.locs={}
    def new(self):
        self.regs+=1
        return Sym(self,self.regs-1)
    def emit(self,*args):
        self.code.append(encode(*args))
        return len(self.code)-1
    def sym(self,s):
        if isinstance(s,Sym): return s
        assert isinstance(s,int)
        if s<0: return self.binary(SUB,0,-s)
        t=self.new()
        if s.bit_length()>IMM:
            take=max(256,IMM//2)
            return self.binary(OR,self.binary(LEFT,s>>take,take),s&((1<<take)-1))
        self.emit(LIT,t.i,0,0,int(s))
        return t
    def binary(self,op,x,y):
        a,b=self.sym(x),self.sym(y)
        t=self.new()
        self.emit(op,t.i,a.i,b.i)
        return t
    def move(self,d,v):
        self.emit(MOV,d.i,self.sym(v).i)
    def fix(self,i):
        self.code[i]|=len(self.code)<<(8+3*REG)
    def var(self,name):
        if name not in self.env: self.env[name]=self.new()
        return self.env[name]
    def call(self,f,args):
        if f=='store':
            assert type(args[0])==int and 1<=args[0]<=8
            self.move(Sym(self,args[0]),args[1])
            return 0
        if f not in self.calls:
            arity=4 if f=='raw' else len(self.procs[f].args.args)
            self.calls[f]=([self.new() for i in range(arity)],self.new(),self.new())
        params,ret,result=self.calls[f]
        assert len(args)==len(params)
        for u,v in zip(params,args): self.move(u,v)
        self.emit(LIT,ret.i,0,0,len(self.code)+2)
        self.links.append((self.emit(JMP),f,self.current))
        out=self.new()
        self.move(out,result)
        return out
    def expr(self,a):
        if isinstance(a,ast.Constant): return int(a.value)
        if isinstance(a,ast.Name):
            if a.id in self.constants: return self.constants[a.id]
            return self.env[a.id]
        if isinstance(a,ast.Call):
            return self.call(a.func.id,[self.expr(x) for x in a.args])
        if isinstance(a,ast.UnaryOp):
            v=self.expr(a.operand)
            if isinstance(a.op,ast.USub): return -v
            if isinstance(a.op,ast.Invert): return ~v
            assert isinstance(a.op,ast.Not)
            return self.binary(EQ,v,0)
        if isinstance(a,ast.BinOp):
            x,y=self.expr(a.left),self.expr(a.right)
            if type(a.op) in BIN: return self.binary(BIN[type(a.op)],x,y)
            name={ast.Mult:'multiply',ast.FloorDiv:'quotient',ast.Mod:'remainder'}[type(a.op)]
            return self.call(name,[x,y])
        if isinstance(a,ast.Compare):
            assert len(a.ops)==1
            x,y=self.expr(a.left),self.expr(a.comparators[0])
            op=type(a.ops[0])
            if op in (ast.Gt,ast.LtE): x,y=y,x
            v=self.binary(EQ if op in (ast.Eq,ast.NotEq) else LT,x,y)
            return self.binary(EQ,v,0) if op in (ast.NotEq,ast.GtE,ast.LtE) else v
        if isinstance(a,ast.IfExp):
            q=self.new()
            i=self.emit(BZ,0,self.sym(self.expr(a.test)).i)
            self.move(q,self.expr(a.body))
            j=self.emit(JMP)
            self.fix(i)
            self.move(q,self.expr(a.orelse))
            self.fix(j)
            return q
        raise TypeError(ast.dump(a))
    def block(self,seq):
        for a in seq:
            self.locs[len(self.code)]=(self.current,a.lineno)
            if isinstance(a,ast.Assign):
                assert len(a.targets)==1 and isinstance(a.targets[0],ast.Name)
                name=a.targets[0].id
                assert name not in self.constants
                val=self.expr(a.value)
                self.move(self.var(name),val)
            elif isinstance(a,ast.Expr):
                self.expr(a.value)
            elif isinstance(a,ast.Return):
                self.move(self.result,self.expr(a.value))
                self.emit(RET,0,self.ret.i)
            elif isinstance(a,(ast.If,ast.While)):
                loop=len(self.code)
                i=self.emit(BZ,0,self.sym(self.expr(a.test)).i)
                self.stack.append((loop,[]) if isinstance(a,ast.While) else None)
                self.block(a.body)
                item=self.stack.pop()
                if item:
                    assert not a.orelse
                    self.emit(JMP,0,0,0,loop)
                    self.fix(i)
                    for j in item[1]: self.fix(j)
                else:
                    j=self.emit(JMP)
                    self.fix(i)
                    self.block(a.orelse)
                    self.fix(j)
            elif isinstance(a,(ast.Break,ast.Continue)):
                loop,exits=next(q for q in reversed(self.stack) if q)
                if isinstance(a,ast.Continue): self.emit(JMP,0,0,0,loop)
                else: exits.append(self.emit(JMP))
            else: raise TypeError(ast.dump(a))
    def build(self):
        self.current='boot'
        result=self.call('verify',[Sym(self,0)])
        self.move(Sym(self,1),result)
        self.emit(HALT)
        while len(self.addr)<len(self.calls):
            f=next(n for n in self.calls if n not in self.addr)
            self.current=f
            self.addr[f]=len(self.code)
            params,self.ret,self.result=self.calls[f]
            if f=='raw':
                rom=self.new()
                self.emit(ROM,rom.i)
                self.move(self.result,raw_primitive(self.c,self.k,rom,*params,self.constants['N']))
                self.emit(RET,0,self.ret.i)
            else:
                proc=self.procs[f]
                self.env={u.arg:v for u,v in zip(proc.args.args,params)}
                self.block(proc.body)
                assert isinstance(proc.body[-1],ast.Return),f
        graph={}
        for i,f,g in self.links:
            self.code[i]=encode(JMP,0,0,0,self.addr[f])
            graph.setdefault(g,set()).add(f)
        seen=set()
        def walk(f,path):
            assert f not in path,f
            if f not in seen:
                for g in graph.get(f,()): walk(g,path|{f})
                seen.add(f)
        walk('boot',set())
        assert len(self.code)<1<<REG and self.regs<min(1<<REG,1<<self.k)
        return self

