"""Finite entries of the rational reduction and the two fields. Standard library.
A machine uses a one-sided blank tape, head at zero, and returns to zero
in state 'done', which idles. An attempted move off the tape is illegal.
The caller supplies the normalized transition table and the bank rows.
"""
from itertools import product
from fractions import Fraction
from collections import Counter
from math import prod

# The integers 0,1,2 mean initial side, middle, final side, respectively.
STEPS = ((0, 1), (1, 1), (1, 2))

def tiles(alphabet, states, start, blank, transition):
    """Enumerate (west,east,south,north,mark), using None for blank edges.
    Distinct admissible local descriptions are distinct choices, even on ties.
    """
    assert set(transition) == set(product(states, alphabet))
    assert start in states and 'done' in states and blank in alphabet
    assert None not in states
    for (q, a), (p, b, v) in transition.items():
        assert p in states and b in alphabet and v in (-1,0,1)
        if q == 'done':
            assert (p,b,v) == (q,a,0)
    letters = list(product(alphabet, [None]+list(states)))
    def move(c):
        return transition[c[1], c[0]] if c and c[1] is not None else None
    for h,v in product(range(3),repeat=2):
        for left,mid,right in product([None] if h==0 else letters,
                                      letters,[None] if h==2 else letters):
            if v==0 and mid!=(blank, start if h==0 else None):
                continue
            if v==2 and h==0 and mid[1]!='done':
                continue
            m=move(mid)
            if m and ((h==0 and m[2]==-1) or (h==2 and m[2]==1)):
                continue
            heads=[u[0] for c,d in ((left,1),(mid,0),(right,-1))
                   if (u:=move(c)) and u[2]==d]
            if len(heads)>1:
                continue
            nxt=(m[1] if m else mid[0],heads[0] if heads else None)
            west=[None] if h==0 else [('x',v,i,h,left,mid) for i,j in STEPS if j==h]
            east=[None] if h==2 else [('x',v,h,j,mid,right) for i,j in STEPS if i==h]
            south=[None] if v==0 else [('y',h,i,v,mid) for i,j in STEPS if j==v]
            north=[None] if v==2 else [('y',h,v,j,nxt) for i,j in STEPS if i==v]
            for sides in product(west,east,south,north):
                yield sides+(h==v==0,)

def alphabet_size(table,size=None):
    """Total choices D. A larger D may be needed for a Boolean reduction."""
    minimum=64*(len(table)+1)+1
    if size is None: return minimum
    if not isinstance(size,int) or size<minimum:
        raise ValueError("D must be an integer greater than 64*(number of tiles+1)")
    return size

def controller(table, choice, spin, private, signs, size=None):
    """Energy. signs(face,colour) reads the bit at the positive bond tail.
    Faces 0 and 2 read at the west and south neighbours, 1 and 3 here.
    Each layer has its own signs, choice and private bit.
    """
    assert spin in (-1,1) and private in (-1,1)
    assert 0<=choice<alphabet_size(table,size)
    if choice>=len(table) or (table[choice][4] and spin==1):
        return -private
    return -prod(signs(i,c) for i,c in enumerate(table[choice][:4]) if c is not None)

def evaluate(v,d,truth):
    """First query is the least significant bit of the truth-table address."""
    assert d>0 and len(v)>0 and len(v)%d==0 and len(truth)==2**(len(v)//d)
    return truth[sum(int(all(a==-1 for a in v[i:i+d]))<<(i//d)
                     for i in range(0,len(v),d))]

def switch(enabled,kind,targets,box,d,truth,J):
    """Term as (constant, Pauli coefficient, bank, kind, targets).
    box iterates spin vectors on the bounding box of anchor and targets.
    Use d=1 and truth=(1,0) for a single nonhalting test (one copy).
    """
    if not enabled:
        return (0,0,None,None,())
    first=box[0]
    if any(v!=first for v in box):
        return (J,0,None,None,())
    bank='A' if kind=='X' or evaluate(first,d,truth) else 'B'
    return (Fraction(J,2),-Fraction(J,2),bank,kind,targets)

def bond(v,w,Ds):
    assert len(v)==len(w)
    return Ds*sum(a!=b for a,b in zip(v,w))

def local_terms(table_list,d,truth,spin_at,choices,private,signs,Ds,J,bank,sizes=None):
    """One copy of one constituent. Pass bank=(j,F,K,entry) where entry
    is energy.translate for U at j and F,K are integer weights. Site
    terms including the three bonds are included only for slot zero.
    sizes[i] is D for machine i, shared by its d independent layers.
    The defaults use the single-machine padding, not a bound for all truth tables.
    """
    j,F,K,entry=bank
    zero=(0,0,0)
    if sizes is None: sizes=[None]*len(table_list)
    assert len(sizes)==len(table_list)
    v=spin_at(zero)
    assert len(v)==len(table_list)*d
    scalar=0
    if j==0:
        scalar=F*entry['F'][0]+K*entry['K'][0]+J*entry['J_mismatch']
        for a in range(3):
            scalar+=bond(v,spin_at(tuple(int(a==b) for b in range(3))),Ds)
        for i,s in enumerate(v):
            scalar+=controller(table_list[i//d],choices[i],s,private[i],signs[i],sizes[i//d])
    rows=[]
    for kind,t in entry['J_rows']:
        coord=[zero]+[p for p,_ in t]
        axes=[range(min(x),max(x)+1) for x in zip(*coord)]
        box=[spin_at(p) for p in product(*axes)]
        rows.append(switch(True,kind,t,box,d,truth,J))
    return scalar,tuple(rows)

def tuned_address(x,axis,k,b,R):
    """Membership in the selected residues by reversing the reporter chain.
    axis is zero-based, as are positions. The word number is axis+1.
    """
    side=2*R+1
    assert b>4*side**3 and k>=1
    for l in reversed(range(k)):
        j,s=divmod(x%b,4)
        if j>=side**3 or s!=(axis+1 if l else 0):
            return False
        x=x//b+(j//side**(2-axis))%side-R
    return True

def tuned_cost(x,signal,k,b,R,centered=False):
    """In units of w; signal[a] means that the central word equals T."""
    if centered:
        return sum((int(tuned_address(z-b//2,a,k,b,R))-int(tuned_address(z,a,k,b,R)))
                   *signal[a] for a,z in enumerate(x))
    return sum(tuned_address(z,a,k,b,R) and not signal[a] for a,z in enumerate(x))

def interval_cost(reference,site,letter):
    """Zero-mean field in units of w, for a reference word over one period."""
    return Fraction(Counter(reference)[letter],len(reference))-int(letter==reference[site])

def disable(neighbours,colours,patch,outside,seven,match):
    """match(x,c,y,d) is compatibility on the directed face x to y."""
    a=dict(outside)
    for col in range(7):
        for x in patch:
            if colours[x]==col:
                a[x]=next(c for c in seven if all(not match(x,c,y,a[y])
                         for y in neighbours[x] if y in a))
    return a

