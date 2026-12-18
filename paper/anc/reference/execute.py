"""Execute generated instructions at full word width without dense registers.
This is an integration test. Bits are runs beginning with a zero sentinel
on the left. A register is the sorted tuple of positions where the bit flips.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import rule as r
from collections import namedtuple
from itertools import product

Slice=namedtuple('Slice','offset')

def runs(x):
    assert x>=0
    y=x^(x<<1)
    out=[]
    while y:
        a=y&-y
        if a.bit_length()<=N: out.append(a.bit_length()-1)
        y-=a
    return tuple(out)

def low(v,width):
    x=0
    for a in v:
        if a>=width: break
        x^=1<<a
    # Decode low transitions.
    t=1
    while t<width:
        x^=x<<t
        t*=2
    return x&((1<<width)-1)

def move(v,k):
    if isinstance(v,Slice):
        assert k<=0
        return Slice(v.offset-k)
    if k>=0: return tuple(i+k for i in v if i+k<N)
    start=sum(i < -k for i in v)
    if start<len(v) and v[start]==-k:
        start+=1
    return (0,)*(start%2)+tuple(i+k for i in v[start:])+(N+k,)*(len(v)%2)

def combine(a,b,add):
    if isinstance(a,Slice):
        assert not add and len(b)==2 and b[0]==0 and b[1]<=B,(a,b,B,add)
        return runs((rom>>a.offset)&((1<<b[1])-1))
    if not a or not b: return (a or b) if add else ()
    positions=sorted(set(a+b+(N,)))
    last=c=x=y=0
    out=[]
    for i,j in zip(positions,positions[1:]):
        x^=i in a
        y^=i in b
        bit=(x+y+c)%2 if add else x&y
        if bit!=last: out.append(i)
        last=bit
        if add:
            c=(x+y+c)//2
            if i+1<j:
                last=(x+y+c)%2
                if last!=bit: out.append(i+1)
    return tuple(out)

def simulate(ctx,image,words):
    global N,B,rom
    N,B=ctx.N,ctx.B
    rom=r.ROM(image,B)
    values=[]
    inputs=iter(words)
    checks=[]
    for op in ctx.ins:
        k=op&255
        a,b,i=((op>>(8+j*ctx.e))&(N-1) for j in range(3))
        if k==r.ZERO: v=()
        elif k==r.INPUT: v=runs(next(inputs))
        elif k==r.SELF: v=Slice(0)
        elif k==r.LIT: v=runs(op>>8)
        elif k==r.INV:
            t=values[a]
            v=t[1:] if t and t[0]==0 else (0,)+t
        elif k in (r.AND,r.ADD):
            v=combine(values[a],values[b],k==r.ADD)
        elif k in (r.SHL,r.SHR):
            step=(1<<i) if sum(j<=i for j in values[b])%2 else 0
            v=move(values[a],step if k==r.SHL else -step)
        elif k in (r.CHECK,r.COPY):
            v=values[a]
            if k==r.CHECK: checks.append(low(v,1))
        else: raise ValueError(k)
        values.append(v)
    assert next(inputs,None) is None and len(checks)==1
    return checks[0],values[-2*ctx.d*len(words):]

def test(d,e):
    global N
    ctx,img=r.build(d,e,256)
    N=ctx.N
    p=r.Numeric(d,e,256,r.ROM(img,ctx.B))
    # All 2^d present, crossing a face in each direction, in an idle box.
    key=[0,0]+([p.m*983+(p.m>>1)] if d==3 else [])
    inputs=[p.t-1]*d
    for corner in product(range(2),repeat=d):
        data=r.pack(dict(offset0=130+corner[0],offset1=130+corner[1],index0=1,index1=1))
        if d==3 and corner[2]: data=0
        pos=key[:]
        if d==3: pos[2]+=corner[2]
        inputs.extend(pos+[data])
    for passed in (1,0):
        if not passed: inputs[2*d]^=1<<40
        ok,outputs=simulate(ctx,img,inputs)
        if ok!=passed: print("native",p.accepts(inputs))
        assert ok==passed,(d,e,passed,ok)
        if e==25:
            actual,faces=r.letter(p,p.graph,inputs)
            assert actual==ok
            assert outputs==[runs(v) for word in faces for v in word]
    # Exercise a graph query at an internal (table-bit) vertex's list.
    h=7
    vertex=((p.N+h)<<9)+3
    x=128+64*((1 if d==2 else 2)*p.D+vertex)
    y=112
    colour=0 if (img[h//8]>>(h%8))&1 else 1
    # At the lane centre the membership field has not yet been linked
    # to its source. Instead test the entry pair and its forced list bit.
    raw1=r.pack(dict(offset0=240,index0=colour+1,offset1=121,index1=1,
                    yFirst=1,end0=1))
    raw2=r.pack(dict(gap0=1,list0=2,yFirst=1))
    inputs=[p.t-1]+[0]*(d-1)
    for c in product(range(2),repeat=d):
        if any(c[1:]): inputs.extend([0]*(d+1))
        else: inputs.extend([x,y]+key[2:]+[raw2 if c[0] else raw1])
    for passed in (1,0):
        if not passed: inputs[2*d]^=3<<34
        ok,outputs=simulate(ctx,img,inputs)
        assert ok==passed,(d,e,'table list',passed,ok)
        if e==25:
            actual,faces=r.letter(p,p.graph,inputs)
            assert actual==ok
            assert outputs==[runs(v) for word in faces for v in word]
    print('executed',d,e,len(ctx.ins),'four cases',flush=True)

if __name__=='__main__':
    for dim in (2,3):
        for exponent in (25,27):
            test(dim,exponent)
