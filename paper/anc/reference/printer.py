"""Executable local rules used for the compensation proof. Zero-based.
The AP signal and the visible CSS patch are opaque read-only records here.
The printed datum of a report tap is its subindex and addressed raw record.
"""
from pathlib import Path
import json
from math import isqrt

RULE = json.loads(Path(__file__).with_name('rule.json').read_text(encoding='utf8'))
def index(name,arity):
    return {tuple(a[:arity]):tuple(a[arity:]) for a in RULE[name]}
FLAGS, SUB, TAP = index('flags',2), index('subcell',3), index('taps',3)
ROUTE, RESET, LEAF = index('routes',5), index('reset',2), index('leaf',2)
SWITCH, CONTEXT = index('switch',2), index('context',2)

def axial(flag, raw, j, o, t):
    cut, start, port = SUB[flag,raw,j]
    width = t-cut
    if not 0 <= o < width:
        return None
    # width, A indicator, command-repeat gate, residue, final position
    return width, int(start and o==0), port, o%16, int(o+1==width)

def read_axis(line, j, o, delta, k, t):
    """line[r] = (flag,raw class) at relative raw index r. abs(delta)<t-1.
    Return tap inside the report at physical offset delta and the new offset.
    """
    def width(r,i):
        return t-SUB[(*line[r],i)][0]
    length = width(0,j)
    if not 0 <= o < length or abs(delta)>=t-1:
        raise ValueError('address')
    x = o+delta
    step = int(x>=length)-int(x<0)
    m,c,d = RULE['walk'][step+1]
    new = x+c*length+d*width(*TAP[j,-1,0])
    return (*TAP[j,m,k],new)

def check_face(end, reset, out_offset, in_offset, same, matching, transverse_equal):
    ok, edge = RESET[int(end),int(reset)]
    return bool(ok and transverse_equal and (matching if edge else same)
                and in_offset==(0 if edge else out_offset+1))

def route(both, terminal, slow, fast, at):
    # fast = (kind, ...payload). kind 0 blank, 1/2 recurrent, 3 (depth,A,B).
    s,f = ROUTE[int(both),int(terminal),slow,fast[0],int(at)]
    if s<0:
        raise ValueError('mode or command')
    return s, (fast if f else (0,))

def clip(x,left,right):
    cls = 0 if x<left else (2 if x>right else 1)
    return (left,x,right)[RULE['clip'][cls]]

def subtree(a,b,left,right):
    x = clip(a,left,right)
    y = clip(a+b,left,right)
    return x-left,y-x

def fast_child(label,i,b):
    branch = isqrt(b**5)
    if i<0 or i>=branch:
        return (0,)
    if label[0]!=3:
        a,c,d=RULE['fast'][label[0]]
        return LEAF[int(i<a),int(i<a+c*b+d)]
    _,depth,ac,bc = label
    size = branch**(depth-1)
    x,y = subtree(ac,bc,i*size,(i+1)*size)
    if not x+y:
        return (0,)
    if depth==1:
        return LEAF[x,x+y]
    return (3,depth-1,x,y)

def outputs(command,gates,offsets,t,b):
    if not all(gates):
        return 0,(0,)
    x,y,z = offsets
    rank = x+t*(y+t*z)
    lane = RULE['lanes'][min(rank,2)]
    s,f = command
    if lane=='fast_from_2':
        return 0,fast_child(f,rank-2,b)
    return RULE['slow'][s][int(lane[-1])],(0,)

def plus(x,y):
    return x[0]+y[0],x[1]+y[1]

def mul(x,y,b):
    # power basis (1,p), p^2=bp-1
    m,n=x
    r,s=y
    return m*r-n*s,m*s+n*r+b*n*s

def terminal(b,D,rho,axes,both):
    """D is common denominator. rho[sign] is a numerator.
    axes consists of (sign, is_A, u_num, next_num) in each direction.
    Returns the slow/fast label and global Q. For one sign use that sign
    on all axes. The bond and transverse copies are additional tests.
    """
    assert len(axes)==3
    if not both and len({r[0] for r in axes})!=1:
        raise ValueError('mixed signs')
    total=(0,0)
    for i,(s,a,u,v) in enumerate(axes):
        if (s not in (-1,1) or a not in (0,1) or
            not 0<=u<=2*D or not 0<=v<=2*D or s*(a*D-rho[s])<v-u):
            raise ValueError('terminal field')
        if both and s<0:
            term=(u-v-a*D,D)
            for j,(_,aj,_,_) in enumerate(axes):
                if i!=j:
                    term=mul(term,(1,-aj),b)
            total=plus(total,term)
    # (b^2-4) w_B = (b-p)(b-2p)
    x,y=mul(total,mul((b,-1),(b,-2),b),b)
    counts=(-y,x+y)
    d=RULE['depth']
    for _ in range(d):
        a,c=counts
        counts=a+c,(b-2)*a+(b-1)*c
    if min(counts)<0 or sum(counts)>isqrt(b**5)**d:
        raise ValueError('geometry too small')
    return (1,(3,d,*counts) if sum(counts) else (0,)), D*(b*b-4)

# Atom format (anchor triple,slot,kind,incidence tuple). The tuple lists
# absolute qubit (anchor,slot) keys. kind Q = singleton with empty tuple.
def restrict(atoms):
    q=set()
    rows={}
    for pos,slot,kind,links in atoms:
        if kind=='Q':
            q.add((pos,slot))
        else:
            q.update(links)
            rows[pos,slot]=(kind,tuple(links))
    return q,rows

def logical(fragment):
    q,rows=fragment
    ix={u:i for i,u in enumerate(sorted(q))}
    pivots={}
    for kind,links in rows.values():
        word=sum(1<<ix[u] for u in links)
        while word:
            key=kind,word.bit_length()
            if key not in pivots:
                pivots[key]=word
                break
            word ^= pivots[key]
    return len(q)-len(pivots)

def local_pair(atom,atoms,radius):
    """Restriction evaluated for this centre from the real complex only."""
    p=atom[0]
    return (atom,)+tuple(sorted(a for a in atoms if a>atom and
         max(abs(x-y) for x,y in zip(p,a[0]))<=2*radius))

def chamber(pair,used):
    """For every reserved context ticket, print this untagged restriction
    in its slot and this sequence of pin choices in the unflagged slots.
    Translate all anchors and incidence addresses by the same vector.
    """
    keep=SWITCH[int(used),1][0]
    fragment=restrict(pair[1-keep:])
    capacity=len(restrict(pair)[0])
    bits=capacity-logical(fragment)
    return fragment, tuple(tuple(RULE['path'][int(i<bits)]) for i in range(capacity))


def visible(index, target, types, css, both, parent, reserve):
    """The visible list payload. Target is the circuit number on each
    distinguished axis. Reserve is the interior circuit for R section 8.
    The legal parent argument is (is_terminal, slow, fast).
    """
    where=reserve if both else (0,0,0)
    return (css,tuple(FLAGS[int(j==k),int(a)][0]
                      for j,k,a in zip(index,target,types)),
            route(both,*parent,index==where))

def axial_class(address,first,last,nboxes):
    if first and address==0:
        return 1
    if last and address==nboxes-1:
        return 2
    return 0

def port(index,axis,sign,span,letter,strip):
    """Values before common fixed padding. strip is an ordered tuple
    of basic records in the appropriate overlap of the proposed letter.
    """
    lo=list(index)
    lo[axis]=(lo[axis]-(sign<0))%span
    hi=lo.copy()
    hi[axis]=(hi[axis]+1)%span
    return (tuple(lo),tuple(hi),strip if hi[axis]==0 else letter)

def locate(ticket,h,point,radius,number):
    """Streaming chamber allocator for one class. 'ticket' is its
    placement reference in the owner chart (the real or a candidate
    anchor site). 'number' is the zero-based ordinal in the stratum
    of fixed axes, over ALL tickets in that stratum. 'point' is the
    common distinguished virtual coordinate. Each stratum gets a box
    of the FREE coordinates. See the paper for path placement.
    """
    step=16*(radius+2)  # radius >= 1
    left=16*((h+47)//48)+step
    radix=(h//2-left)//step-1
    if radix<=0:
        raise ValueError('insufficient space')
    dest=[]
    for x in ticket:
        if abs(x-point)<=10*radius:
            dest.append(x)
        else:
            number,r=divmod(number,radix)
            dest.append(left+step*r+x%16)
    if number:
        raise ValueError('stratum overflow')
    return tuple(dest)

def move(fragment,shift):
    def tr(u):
        return tuple(x+y for x,y in zip(u[0],shift)),u[1]
    qs,rows=fragment
    return ({tr(q) for q in qs},
            {tr(w):(k,tuple(tr(q) for q in ns)) for w,(k,ns) in rows.items()})

def install(pair,real_atoms,h,point,radius,number):
    """Given one catalogue ticket (absolute positions in the owner lift)
    and its ordinal, compute the fragment and the unflagged pin choices.
    """
    a=pair[0]
    used=a in real_atoms and local_pair(a,real_atoms,radius)==pair
    dest=locate(a[0],h,point,radius,number)
    fragment,pins=chamber(pair,used)
    return move(fragment,tuple(x-y for x,y in zip(dest,a[0]))),pins

