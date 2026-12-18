from itertools import product
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
if not __debug__: raise RuntimeError('run with assertions enabled')

import ap
import machine as m
from model import Reader,bench
from reference import execute as transitions

def extensions(k,inputs):
    masks,edges=ap.TABLE[k]
    adj=[[] for _ in masks]
    for (i,j),v in edges.items():
        adj[i].append((j,v)); adj[j].append((i,v))
    state=masks.copy()
    for i,b in enumerate(inputs): state[i]=2-b
    def solve(a,queue):
        while queue:
            i=queue.pop()
            for j,r in adj[i]:
                d=a[j] & (a[i] if r==1 else ~a[i])
                if not d: return
                if d!=a[j]:
                    a[j]=d
                    if d.bit_count()==1: queue.append(j)
        j=next((i for i,v in enumerate(a) if v.bit_count()>1),None)
        if j is None:
            yield 2-a[3],2-a[4]
        else:
            d=a[j]
            while d:
                b=a.copy()
                b[j]=d&-d
                d-=b[j]
                yield from solve(b,[j])
    return list(solve(state,[i for i,t in enumerate(state) if t.bit_count()==1]))

def gadgets():
    n=0
    for k in range(11):
        for a,b,c in product((0,1),repeat=3):
            value=(None,None,None,None,1-a,a&b,(a+b+c)&1,b if c else a,
                   b if c else a,a,a)[k]
            target=[(0,0),(1,0)] if value is None else [(value,(a+b+c)//2 if k==ap.ADD else 0)]
            assert sorted(extensions(k,(a,b,c)))==target
            n+=1
    print('AP gadgets:',n,'input triples including ignored inputs, exact extension multiplicities')

def tick(reader):
    # Execute the actual straight-line AP word program at full width.
    # The test ROM has an instruction at address pc plus unrelated sentinel bits.
    c=reader.c
    T=transitions
    T.N=c.N
    W=reader.compiler.N
    def run(x,off=0): return tuple(i+off for i in T.runs(x))
    def trial(op,x,z):
        pc=13
        regs=[3,1,21,12,42,19,5,6,17,x,z,991]
        dest=11 if op<=m.LT else 0
        val=101
        instr=m.encode(op,dest,9,10,val)
        rom=run(73)+run(instr,m.CODE+(pc<<9))
        mem=sum((run(v,i*W) for i,v in enumerate(regs)),())
        values=[]
        for ins in c.ins:
            k=ins&255
            a,b,d=[(ins>>(8+i*c.e))&(c.N-1) for i in range(3)]
            if k==ap.ZERO: v=()
            elif k==ap.SELF: v=rom
            elif k==ap.INPUT: v=mem if len(values)==m.RAM else run(pc)
            elif k==ap.LIT: v=run(ins>>8)
            elif k==ap.INV:
                v=values[a]
                v=v[1:] if v and not v[0] else (0,)+v
            elif k in (ap.AND,ap.ADD):
                v=T.combine(values[a],values[b],k==ap.ADD)
            elif k in (ap.SHL,ap.SHR):
                shift=(1<<d) if sum(i<=d for i in values[b])%2 else 0
                v=T.move(values[a],shift if k==ap.SHL else -shift)
            else:
                assert k==ap.COPY
                v=values[a]
            values.append(v)
        assert [values[i] for i in c.outputs]==[run(v) for v in regs[1:9]]
        nxt=pc if op==0 else pc+1
        if op==m.RET: nxt=x
        if op==m.JMP or (op==m.BZ and not x): nxt=val
        assert values[c.next[1]]==run(nxt)
        want=mem
        if dest:
            if op==m.ROM: zrun=rom
            elif op==m.SUB and x<z: zrun=tuple(i for i in run((z-x)-1) if i)
            else:
                new=[regs[11],val,x,None,x+z,x-z,x&z,x|z,x^z,x<<z,x>>z,int(x==z),int(x<z)][op]
                zrun=run(new)
            if op==m.SUB and x<z:
                flips={0,W}^set(run(z-x-1))
                zrun=tuple(sorted(flips))
            want=tuple(i for i in mem if i<dest*W)+tuple(i+dest*W for i in zrun)
        assert values[c.next[0]]==want,(op,x,z)
    for op in range(len(m.OPS)):
        for x,z in ((0,1),(7,7),(15,3)):
            trial(op,x,z)
    print('CPU: 48 full-width transitions, all 16 opcodes, PC, memory and 8 outputs')

def graph(reader):
    c=reader.c
    g=reader.graph(5)
    W=reader.compiler.N
    def vertex(t,w,h,v=3):
        return (((t*(1<<m.FRAME)+w)*c.N+h)*512)+v
    hits=0
    reps={}
    for w,ins in enumerate(c.ins):
        op=ins&255
        a,b,d=[(ins>>(8+j*c.e))%(1<<c.e) for j in range(3)]
        assert (reader.image>>(c.hdr+w*c.B))&((1<<c.B)-1)==ins
        reps[op]=w
        levels={0,c.N-1}
        if op in (ap.SHL,ap.SHR):
            assert d<c.e
            z=1<<d if op==ap.SHL else c.N-(1<<d)
            levels.update((z-1,z))
        for h in levels:
            sources=[None]*3
            if op>=ap.INV: sources[0]=vertex(0,a,h)
            if op in (ap.AND,ap.ADD): sources[1]=vertex(0,b,h)
            if op==ap.ADD and h: sources[2]=vertex(0,w,h-1,4)
            if op in (ap.SHL,ap.SHR):
                s=h+(1 if op==ap.SHR else -1)*(1<<d)
                if 0<=s<c.N: sources[1]=vertex(0,a,s)
                sources[2]=vertex(0,b,d)
            for v,src in enumerate(sources):
                j=vertex(0,w,h,v)
                info=g.decode(j)
                assert info[:5]==(1,w,h,v,op)
                assert info[5]==(src is not None)
                if src is None: assert info[7]==2
                else:
                    assert info[6]==src<j and info[7]==3
                    assert g.edge(src,j,g.decode(src),info)==1
                hits+=1
            mask=g.decode(vertex(0,w,h))[7]
            if op in (ap.ZERO,ap.SELF,ap.LIT):
                bit=0 if not op else ((reader.image>>h)&1 if op==ap.SELF else (ins>>(8+h))&1)
                assert mask==2-bit
            elif op==ap.INPUT: assert mask==(3 if w==m.RAM and h<W else 2)
            else: assert mask==3
    for op,w in reps.items():
        masks,edges=ap.TABLE[op]
        # All local masks and every possible local edge field in the generated ROM.
        offset=c.B//8+len(ap.OPS)*512+op*65536
        table=reader.image.first[offset:offset+65536]
        for i in range(512):
            if i>=5: assert g.decode(vertex(0,w,0,i))[-1]==masks[i]
            for j in range(i+1,512):
                v=i*512+j
                assert (table[v//4]>>(2*(v%4)))&3==edges.get((i,j),0)
        for (a,b),value in edges.items():
            x,y=vertex(0,w,0,a),vertex(0,w,0,b)
            assert g.edge(x,y,g.decode(x),g.decode(y))==value
    for t in (1,g.last):
        for w in (m.PC,m.RAM):
            for h in (0,W-1,W,c.N-1):
                p=vertex(t,w,h,0)
                src=vertex(t-1,c.next[w-m.RAM],h)
                assert g.decode(p)[4:]==(ap.COPY,1,src,3)
    for i in (-1,0,1):
        t=g.last+i
        for h in (0,1,2,W-1,W,c.N-1):
            want=3 if i<0 else (2 if i>0 else 2-((5>>h)&1))
            assert g.decode(vertex(t,c.outputs[1],h))[-1]==want
            assert g.decode(vertex(t,c.outputs[0],h))[-1]==(1 if i==h==0 else (2 if i>0 else 3))
    for face in range(6):
        for h in (0,1,W-1,W,c.N-1): assert g.out(face,h)==vertex(g.last,c.outputs[face+2],h)
    for i in range(len(reader.compiler.code)):
        assert reader.image.instruction(i)==reader.compiler.code[i]
    print('ROM:',len(c.ins),'AP words,',hits,'pin cases,',len(reps)*512*511//2,
          'local pairs,',len(reader.compiler.code),'reader instructions')

def lists():
    from types import SimpleNamespace
    import model
    # Recompile the actual missing-guard variant, with no file edits.
    source=Path(m.__file__).read_text(encoding='utf8')
    mutant={}
    exec(source.replace('fits&bits(', 'bits('),mutant)
    # Genuine AP box addresses large enough for the entire graph.
    a=Reader(16,bench(n=16384))
    vm=a.emulator()
    c=a.c
    compiler=mutant['Compiler'](c,16,a.params,model.SOURCE).build()
    bad=model.Emulator(SimpleNamespace(compiler=compiler,image=model.Image(c,compiler)))
    n=a.r.N
    plane=1967<<(n-1)
    g=a.graph(1)
    def test(t,w,h,true,vis):
        index=(((t<<m.FRAME)+w)*c.N+h)*512+3
        x=128+64*((2<<(n//4))+index)
        assert x<1<<n
        for axis in (0,1):
            address=x+(112<<n) if not axis else 112+(x<<n)
            addr=address+(plane<<(2*n))
            for lane in range(2):
                p=ap.pack({'offset'+str(axis):240,'end'+str(axis):1,'index'+str(axis):lane+1,
                           'offset'+str(1-axis):121,'index'+str(1-axis):1,
                           ('xFirst' if axis else 'yFirst'):1})
                q=ap.pack({'gap'+str(axis):1,'list'+str(axis):2,('xFirst' if axis else 'yFirst'):1})
                u=addr+(p<<(3*n+11))
                v=addr+(q<<(3*n+11))
                assert a.raw(vis,u,0,4) and a.raw(vis,v,0,4)
                expected=lane==1-true
                assert a.raw(vis,u,v,axis)==expected
                actual=vm.run('raw',vis,u,v,axis)
                assert actual==expected,(w,h,vis,axis,lane,expected,actual)
                if h in (a.compiler.N,a.compiler.N+m.CODE+1):
                    assert bad.run('raw',vis,u,v,axis)!=expected
    for h in (0,1,c.hdr+8,m.CODE,m.CODE+9,a.image.end-2,a.image.end):
        test(0,1,h,(a.image>>h)&1,0)
    for vis in (0,1): test(g.last,c.outputs[1],0,vis,vis)
    test(g.last,c.outputs[0],0,1,0)
    for h in (a.compiler.N,2*a.compiler.N, c.N-1):
        test(g.last,c.outputs[1],h,0,1)
    assert (a.image>>(m.CODE+1))&1
    test(0,1,a.compiler.N+m.CODE+1,0,0)
    print('Self-read: 56 planar list entry pairs through native and bytecode, including text and final copies, missing guard killed')

def legacy():
    # Isolate the historical ambiguity. This reader has no mixed-mode
    # output opcode because the letter tag controls the entire window.
    from reference import address,material,planes
    layer=material.Layer(64,radius=1)
    circuit=planes.Circuit(1,layer)
    layout=address.Layout(1)
    for i,(name,x,y) in enumerate(circuit.gates,layout.start):
        assert layout.gate(i)==(1+planes.OPS.index(name),x,y)
    modes=[material.Primary((0,0,0)),material.Primary((0,0,0),offset=(0,0,0))]
    n=0
    for center in (0,1):
        word=[modes[center]]*27
        assert circuit.op('output',tuple(word),0).active==bool(center)
        for i in range(27):
            if i==13: continue
            mixed=word.copy()
            mixed[i]=modes[1-center]
            assert circuit.op('output',tuple(mixed),0)==0
            n+=1
    print('the tuned construction baseline:',len(circuit.gates),'gate addresses and',n,'single-neighbour opcode-10 disagreements rejected')

def run():
    legacy()
    gadgets()
    a=Reader()
    tick(a)
    graph(a)
    lists()
if __name__=='__main__': run()

