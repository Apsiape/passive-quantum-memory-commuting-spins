import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
if not __debug__: raise RuntimeError('run with assertions enabled')
"""Individual entry queries. See the paper appendix for the two scale choices."""
import argparse
import json
from fractions import Fraction
from model import Reader,config,bench
import machine as m
import energy
import sparse

def reader(name,small=False,large=False):
    opts=dict(both=name=='R8',sign=-1 if name.endswith('-') else 1)
    if large: return Reader(256,config(k=256,r=1<<236,u=1024,**opts))
    if small: return Reader(16,bench(n=32,h=1024,cat=768,**opts))
    return Reader(96,config(**opts))

def manifest(a):
    c=a.c
    return dict(k=a.k,n=a.r.N,log2_h=a.r.H,log2_U=a.r.U,R=a.r.R,E_radius=a.r.ER,
                log2_register_bits=3*a.k,log2_port_bits=c.e,log2_ticks=128*a.k,
                word_slot=c.B,frame_words=len(c.ins),log2_frame_stride=m.FRAME,
                next=c.next,outputs=c.outputs,bytecode=len(a.compiler.code),
                registers=a.compiler.regs,first_bytes=len(a.image.first),
                bytecode_offset_bits=m.CODE,text_bytes=len(a.image.second),
                image_sha256=a.image.sha)

def number(s):
    return int(s,0)

def literal(a,s):
    from test_letters import constant_terminal,word
    if s=='terminal': return constant_terminal(a.r)
    if s=='idle': return word(a.r,(332,117,71),(8,)*3,(16,)*3)
    v=number(s)
    if v<0: raise ValueError('unsigned letter')
    return v

def gate(a,i,visible):
    c=a.c
    if i<0: raise ValueError('nonnegative vertex')
    t=i>>(c.e+9+m.FRAME)
    live,w,h,v,op,connected,parent,mask=a.graph(visible).decode(i)
    return dict(vertex=i,frame=t,word=w,bit=h,local=v,live=bool(live),
                op=m.ap.OPS[op] if live else 'padding',mask=mask,
                source=parent if live and connected else None)

def query(a,name,small,op,args):
    mode=name.rstrip('+-')
    if op=='manifest': return manifest(a)
    if op=='vertex':
        return gate(a,number(args[0]),number(args[1]) if len(args)>1 else 0)
    if op=='pin':
        t,w,h,v=args[:4]
        g=a.graph()
        t=g.last if t=='last' else number(t)
        w=a.c.outputs[1] if w=='visible' else number(w)
        h=1<<(3*a.k) if h=='W' else number(h)
        if not (0<=h<a.c.N and 0<=w<1<<m.FRAME and 0<=number(v)<512): raise ValueError('pin')
        i=((((t<<m.FRAME)+w)<<a.c.e)+h)*512+number(v)
        return gate(a,i,number(args[4]) if len(args)>4 else 0)
    if op=='edge':
        i,j=map(number,args)
        if not 0<=i<j: raise ValueError('use increasing, distinct vertices')
        g=a.graph()
        return ('none','equal','unequal')[g.edge(i,j,g.decode(i),g.decode(j))]
    if op=='cpu':
        i=number(args[0])
        if not 0<=i<len(a.c.ins): raise IndexError(i)
        z=a.c.ins[i]
        return dict(op=m.ap.OPS[z&255],fields=[(z>>(8+j*a.c.e))&(a.c.N-1) for j in range(3)],
                    literal=z>>8 if (z&255)==m.ap.LIT else None)
    if op=='text':
        i=number(args[0])
        if not 0<=i<len(a.compiler.code): raise IndexError(i)
        k,d,x,y,v=m.unpack(a.image.instruction(i))
        src=max((j for j in a.compiler.locs if j<=i),default=None)
        return dict(op=m.OPS[k],destination=d,left=x,right=y,immediate=v,
                    source=a.compiler.locs[src] if src is not None else 'boot')
    if op=='rom':
        i=number(args[0])
        if i<0: raise IndexError(i)
        return a.image>>i&1
    if a.k==256 or m.FRAME!=18: raise ValueError('use a graph, text or ROM lookup at this scale')
    host=None if small else sparse.Host(a)
    r=a.r if small else host.r
    parse=(lambda s:literal(a,s)) if small else host.parse
    valid=r.valid if small else host.valid
    def letter(s):
        w=parse(s)
        if not valid(w): raise ValueError('not an alphabet letter')
        return w
    if op=='alphabet': return bool(valid(parse(args[0])))
    if op=='bond': return bool(r.bond(number(args[0]),letter(args[1]),letter(args[2])))
    if op=='site': return energy.site(r,letter(args[0]),mode)
    if op=='row': return energy.row_terms(r,letter(args[0]),number(args[1]),bool(number(args[2])))
    if op=='energy':
        w=letter(args[0])
        return energy.translate(r,lambda *p:w,mode,number(args[1]))
    if op=='visible':
        if not small: raise ValueError('use --bench for dense emission, or pin last visible BIT 3 for full output lists')
        ix=[number(t) for t in args[:3]]
        if any(i<0 or i>=1<<(r.H+r.U) for i in ix): raise ValueError('index')
        index=sum(x<<(j*r.G) for j,x in enumerate(ix))
        ok,values=a.direct(index,letter(args[3]))
        if not ok: raise ValueError('rejected proposal')
        return hex(values[0])
    raise ValueError(op)

def readable(x):
    if isinstance(x,sparse.Run): return dict(transitions=x.f)
    if isinstance(x,Fraction):
        return str(x) if max(x.numerator.bit_length(),x.denominator.bit_length())<1024 else [hex(x.numerator),hex(x.denominator)]
    if isinstance(x,int) and x.bit_length()>1024: return hex(x)
    if isinstance(x,dict): return {k:readable(v) for k,v in x.items()}
    if isinstance(x,(tuple,list)): return [readable(v) for v in x]
    return x

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--variant',choices=['U+','U-','R+','R-','R8'],default='U+')
    scales=parser.add_mutually_exclusive_group()
    scales.add_argument('--bench',action='store_true')
    scales.add_argument('--large',action='store_true')
    scales.add_argument('--scale',type=int,metavar='K',help='compile with growing layout at n=2^K')
    parser.add_argument('op',choices='manifest vertex pin edge cpu text rom alphabet bond site row energy visible'.split())
    parser.add_argument('args',nargs='*')
    opts=parser.parse_args()
    if opts.scale is None:
        a=reader(opts.variant,opts.bench,opts.large)
    else:
        import bounds
        k=opts.scale
        m.scale_layout(k)
        a=Reader(k,config(k=k,both=opts.variant=='R8',sign=-1 if opts.variant.endswith('-') else 1))
        bounds.certify(a)
        for i,v in enumerate(a.compiler.code):
            assert a.image.instruction(i)==v
    print(json.dumps(readable(query(a,opts.variant,opts.bench,opts.op,opts.args)),indent=2))

