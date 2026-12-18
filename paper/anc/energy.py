"""One translate of U (U4), R (5) or R8 (26). Exact basis (1,p).
Caller supplies alphabet letters. Rows are indexed by slot, never enumerated.
"""
from fractions import Fraction

def qmul(a,c,b):
    x,y=a
    z,t=c
    return x*z-y*t,x*t+y*z+b*y*t

def fast_value(r,f):
    if not f: return (0,0)
    b=r.base()
    if f<3:
        a,c,d=int(f==1),int(f==2),0
    else:
        d,a,c=(f>>2)&127,r.low(f>>9,r.C),f>>(r.C+9)
    # w_B=lambda/Delta, w_A=(1-p) w_B, Q=D Delta^2.
    den=r.mesh(b)*(b*b-4)**2
    x=qmul((a+c,-a),(b*b-2,-b),b)
    for _ in range(d): x=qmul(x,(0,1),b)
    return tuple(Fraction(t,den) for t in x)

def center(r,word):
    if word&1:
        triple=r.terminal_center(word)
        return (sum((r.get(triple,i,r.AX)&1)<<i for i in range(3)),
                r.terminal_command(triple),0)
    x=r.basic_at(word,r.MID)
    return x&7,r.low(x>>15,r.CMD),x>>(15+r.CMD)

def site(r,word,variant):
    assert variant in ('R','U','R8') and r.BOTH==(variant=='R8')
    if hasattr(r,'sparse_cost') and variant=='R8': return r.sparse_cost(word)
    t,cmd,_=center(r,word)
    slow=cmd&3
    # F indexes (1,p), K indexes (1,sqrt(2)).
    if variant=='U':
        return {'F':(r.SIGN*t.bit_count(),0),'K':(int(slow!=0),0)}
    x,y=fast_value(r,cmd>>2)
    return {'F':(r.SIGN*t.bit_count()+2*x,-3*r.SIGN+2*y),
            'K':(int(slow==1),int(slow==2))}

def row_terms(r,word,j,enabled):
    # Each returned term has coefficient J and operator (I-S)/2.
    if not 0<=j<16384: raise IndexError(j)
    if not enabled: return ()
    cells=0 if word&1 else center(r,word)[2]
    v=r.row(r.find(cells,(r.MID<<14)+j))
    if v&3==2: return ()
    out=[]
    if v:
        name='X' if v&3==1 else 'Z'
        targets=[]
        v>>=2
        while v:
            key=r.shift_ref(r.MID,v&((1<<20)-1))
            targets.append((tuple(r.coord(key>>14,i) for i in range(3)),key&16383))
            v>>=20
        out.append((name,tuple(targets)))
    out.append(('Z',(((0,0,0),j),))) # private bank slot
    return tuple(out)

def translate(r,letter,variant,slot):
    """letter(x,y,z) is a read-only accessor on the radius-ten collar."""
    word=letter(0,0,0)
    memo={}
    def match(p,i):
        a=letter(*p)
        b=letter(*(x+(j==i) for j,x in enumerate(p)))
        key=(i,a,b)
        if key not in memo: memo[key]=r.bond(i,a,b)
        return memo[key]
    loss=sum(not match((0,0,0),i) for i in range(3))
    def intact():
        for x in range(-10,11):
            for y in range(-10,11):
                for z in range(-10,11):
                    p=(x,y,z)
                    for i in range(3):
                        if p[i]<10 and not match(p,i): return False
        return True
    enabled=not loss and intact()
    return dict(site(r,word,variant),J_mismatch=loss,enabled=enabled,
                J_rows=row_terms(r,word,slot,enabled))

