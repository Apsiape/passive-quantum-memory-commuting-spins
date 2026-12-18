"""Exhaustive check for the finite compensation interface, with full AP pitch.
Run python -I -B check.py. No libraries outside Python's standard library.
"""
import sys
from pathlib import Path
from collections import Counter
from itertools import product
import hashlib
import json
import math

if not __debug__:
    raise RuntimeError('assertions must be on')
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
import printer as p
from compile_rule import build
T=p.RULE
bits=(0,1)
D=(-1,0,1)
xy=tuple(product(D,repeat=2))
xyz=tuple(product(D,repeat=3))

def start():
    raw=(root/'rule.json').read_bytes()
    assert json.loads(raw)==build()
    assert (T['format'],T['sub'],T['report'],T['depth'])==(1,16,2,64)
    print('rule.json sha256',hashlib.sha256(raw).hexdigest(),flush=True)
    for name,table,count in [('flags',p.FLAGS,4),('subcell',p.SUB,144),
         ('taps',p.TAP,240),('routes',p.ROUTE,96),('switch',p.SWITCH,4),
         ('reset',p.RESET,4),('leaf',p.LEAF,3),('context',p.CONTEXT,4)]:
        assert len(T[name])==len(table)==count
    assert T['walk']==[[-1,0,1],[0,0,0],[1,-1,0]]

# Static frame on every site ever reached by a varying planar word.
frame=T['frame']
L=frame['box']
centres=[frame['start']+frame['pitch']*i for i in range(frame['lanes'])]
assert centres==list(range(140,1967,281)) and L==1967 and frame['gap']==41
tracks=frame['tracks']
assert tracks==[24,56,88,104,152,184,216]
band=sorted(v+u for v in centres for u in D)

def code(i,j,t):
    return ((i+1)*t+j if i<6 else t**5+j)%7

def axial_raw(x):
    j,r=divmod(x+120,281)
    return j%7,r,(x//L,x%L==0,x%L==L-1,r==239,max(0,r-239))

ax={x:axial_raw(x) for x in range(-4,L+4)}
def static(x,y,mark):
    i,a,u=ax[x]
    j,b,v=ax[y]
    assert max(a,b)>=240  # no solid/solid index at any such site
    w=-1
    if a>=240 and b in tracks:
        w=code((i+1)%7,j,tracks.index(b))
    if b>=240 and a in tracks:
        w=code(i,(j+1)%7,tracks.index(a))
    return u,v,w,(int(i==j) if mark and a>=239 and b>=240 else -1)

def hist(rows):
    first=None
    count=0
    for row in rows:
        count+=1
        if first is None:
            first=row
        assert row==first
    assert first
    return count

def body():
    book=[tuple(code(i,j,t) for t in range(7)) for i,j in product(range(7),repeat=2)]
    assert all(len(set(x))==7 for x in book)
    assert len({x[:4] for x in book})==len({x[4:] for x in book})==49
    placements=0
    # For each 9-site word retain the entire static vector and a
    # description of the signal arguments. A counter needs its first
    # incoming residue and the vertical/horizontal update sequence only.
    def address(z):
        j,r,_=ax[z]
        return (j if 259<=r<=261 else -1, sum(v<z-1 for v in centres))
    for marked in bits:
        vocab={}
        rows=Counter()
        for x in range(2,L-2):
            for y in (range(2,L-2) if x in band else band):
                key=tuple(static(x+dx,y+dy,marked) for dx,dy in xy)
                rows[vocab.setdefault(key,len(vocab)),*address(x),*address(y)]+=1
        assert sum(rows.values())==82005
        for mode in (('E','N') if marked else ('0','V','H','X','CV','CH')):
            def trials():
                for a,b in product(range(-1,6),repeat=2):
                    if (a>=0)!=(mode in ('V','X','E','N','CV')): continue
                    if (b>=0)!=(mode in ('H','X','E','N','CH')): continue
                    if mode=='E' and a!=b or mode=='N' and a==b: continue
                    result=Counter()
                    for (w,i,rx,j,ry),n in rows.items():
                        u = (i+(b<ry))%7 if mode=='CH' and i>=0 else int(i==a and a>=0)
                        v = (j+(a<rx))%7 if mode=='CV' and j>=0 else int(j==b and b>=0)
                        result[w,u,v]+=n
                    yield result
            placements+=hist(trials())
    assert placements==97
    print('AP planar interior: 82005 varying-anchor candidates, 8 cases,',placements,'settings',flush=True)

def cuts():
    count=trials=0
    # Through link, cap, exterior-only pulse, list, counter endpoints
    for axis,side,left,right in product(bits,bits,('0','P','K'),('0','P','K',*range(1,64))):
        if 'K' in (left,right) and 'P' in (left,right): continue
        if left=='K' and isinstance(right,int): continue
        mask=right if isinstance(right,int) else 63
        choices=[i for i in range(6) if mask>>i&1] if (
            'P' in (left,right) or isinstance(right,int)) else [-1]
        def dictionary(sel):
            result=Counter()
            for a,b in product(band,range(2*side-2,2*side)):
                word=[]
                for dx,dy in xy:
                    x,y=(a+dx,b+dy) if not axis else (b+dx,a+dy)
                    u,v=(x,y) if not axis else (y,x)
                    idx=ax[u][0]
                    kind=right if v>=0 else left
                    pulse=allowed=end=counter=-1
                    if kind=='K':
                        value=(idx+int(v<0))%7
                        if v in (-1,0): end=value
                        if u in centres: counter=value
                    elif kind!='0':
                        if v==0 and isinstance(kind,int): allowed=mask>>idx&1
                        if u in centres: pulse=int(idx==sel)
                    word.append((static(x,y,False),pulse,allowed,end,counter))
                result[tuple(word)]+=1
            assert sum(result.values())==42
            return result
        trials+=hist(dictionary(k) for k in choices)
        count+=1
    assert count==532
    print('AP planar cuts: both axes and sides, all 63 nonempty masks,',count,'cases,',trials,'settings',flush=True)

def motion():
    # Keep BOTH old and new 27-site words at every affected anchor.
    patterns={}
    for r in range(L):
        flags=tuple(ax[u][2][:3] for u in range(r-3,r+4))
        patterns.setdefault(flags,r)
    assert len(patterns)==9
    cases=[(y,(a,0,-b),None) for a,b in product(bits,repeat=2) for y in patterns.values()]
    for s,d in product((-1,1),range(3)):
        cases.append((0,tuple(0 if s*z+d>0 else None for z in D),-s*d))
    def changes(c):
        result=Counter()
        for i in D:
            for j in {u+t for u in path if u is not None for t in D}:
                w=[]
                for dx,dy,z in xyz:
                    x,r=c+i+dx,y+j+dy
                    if z==plane:
                        old=(static(x,r,False),2 if x==c else 0)
                    else:
                        old=(ax[x][2][:3],ax[r][2][:3])
                    w.append((old,int(x==c and path[z+1]==r-y)))
                assert any(b for _,b in w)
                result[tuple(w)]+=1
        return result
    settings=0
    for y,path,plane in cases:
        settings+=hist(changes(c) for c in centres)
    assert len(cases)==42 and settings==294
    print('AP vertical: 36 moves and 6 launches,',settings,'paired histogram settings',flush=True)


def axes():
    for hit,a in product(bits,repeat=2):
        assert p.FLAGS[hit,a]==((2 if a else 1) if hit else 0,)
    for f,r,j in product(range(3),range(3),range(16)):
        assert p.SUB[f,r,j]==(int((f,r,j)==(2,2,15)),int(f>0 and r==2 and j==0),int(r==1 and j==0))
    # All possible endpoints of a word of repeats. Interior offsets are
    # affine, with no branches except zero, end and the step predicates.
    for j,m,k in product(range(16),D,range(-2,3)):
        u,i=p.TAP[j,m,k]
        assert 16*u+i==j+m+k and abs(u)<=1 and 0<=i<16
    for f in range(3):
        loss=sum(p.SUB[f,2,j][0] for j in range(16))
        A=sum(p.SUB[f,2,j][1] for j in range(16))
        assert loss==int(f==2) and A==int(f!=0)
        assert all(not any(p.SUB[f,r,j][:2]) for r in (0,1) for j in range(16))
    for e,r in product(bits,repeat=2):
        assert p.RESET[e,r]==(int(e==r),r)
    for e,r,same,match,trans,ok in product(bits,repeat=6):
        out=4
        new=(0 if r else 5) if ok else 3
        assert p.check_face(e,r,out,new,same,match,trans)==bool(
            e==r and ok and trans and (match if e else same))
    # All nine address charts. Internal cuts are not circuit resets.
    for box,site in product(range(3),repeat=2):
        r=(1 if (box,site)==(1,1) else 2 if (box,site)==(2,2) else 0)
        assert p.axial_class([1,0,2][box],site==1,site==2,3)==r
    for cut in bits:
        # t=0 modulo 16, a window of 9 meets at most one reset.
        for left in range(10):
            a=tuple((i-cut)%16 for i in range(-left,0))+tuple(range(9-left))
            assert len(set(a))==9
    for fl in product(range(3),repeat=3):
        # Intersections of all flag planes. Preserve the full product
        # including missing corners, not just the sum of three losses.
        for raw in product(range(3),repeat=3):
            v=[16*32-sum(p.SUB[f,r,j][0] for j in range(16)) for f,r in zip(fl,raw)]
            assert v==[512-int(f==r==2) for f,r in zip(fl,raw)]
    # Check the physical walker independently at all offsets and moves of
    # a 16-period prototype on all local length triples. The general test
    # is the above table/affine check and the inequalities in the proof.
    n=0
    for prev,cur,nxt in product(bits,repeat=3):
        # Independent raw classes, including impossible but safe triples.
        line={a:(2 if u else 1,2) for a,u in zip(D,(prev,cur,nxt))}
        seq=[(a,j,x) for a,u in zip(D,(prev,cur,nxt)) for j in range(16)
                    for x in range(16-int(u and j==15))]
        for b0,(r,j,o) in enumerate(seq):
            if r: continue
            for delta in range(-14,15):
                u,v,new=seq[b0+delta]
                for k in range(-2,3):
                    assert p.read_axis(line,j,o,delta,k,16)==(*divmod(16*u+v+k,16),new)
                    n+=1
    print('lift: 144 axial rows, 240 affine taps, 729 flag/endpoint triples, 64 face cases;',n,'prototype walks',flush=True)

def commands():
    assert T['slow']==[[0,0],[2,0],[1,1]] and T['lanes']==['slow0','slow1','fast_from_2']
    assert T['fast']==[[0,0,0],[1,1,-2],[1,1,-1]]
    assert T['clip']==[0,1,2]
    for x,y in ((0,0),(0,1),(1,1)):
        assert p.LEAF[x,y]==(2*y-x,)
    for both,mode,s,f,at in product(bits,bits,range(3),range(4),bits):
        enabled=((s,f) in ((1,0),(1,3)) if mode else
                 (s,f) in ((0,0),(1,0),(2,0),(0,1),(0,2),(0,3)))
        enabled=enabled and (f==0 or both)
        actual=p.ROUTE[both,mode,s,f,at]
        assert actual==((s*at,f*at) if enabled else (-1,-1))
    # No numerical size bound on a count or on the branching. Each
    # possible weak order is checked as a linear expression in independent
    # distances between consecutive distinct endpoints.
    def vector(rank,N):
        return tuple(int(i<rank) for i in range(N-1))
    def minus(v,w):
        return tuple(a-b for a,b in zip(v,w))
    count=0
    for N in range(2,6):
        for a,tot,l,m,r in product(range(N),repeat=5):
            if len({a,tot,l,m,r})<N or a>tot or not l<m<r: continue
            def clipped(x,i,j):
                sel=T['clip'][0 if x<i else 2 if x>j else 1]
                return vector((i,x,j)[sel],N)
            def amounts(i,j):
                first=clipped(a,i,j)
                return minus(first,vector(i,N)),minus(clipped(tot,i,j),first)
            for i,j in ((l,m),(m,r),(l,r)):
                red,blue=amounts(i,j)
                assert red==tuple(int(i<=k<j and k<a) for k in range(N-1))
                assert blue==tuple(int(i<=k<j and a<=k<tot) for k in range(N-1))
                assert p.subtree(a,tot-a,i,j)==(sum(red),sum(blue))
            for u,v,w in zip(amounts(l,m),amounts(m,r),amounts(l,r)):
                assert all(x+y==z for x,y,z in zip(u,v,w))
            count+=1
    assert count==32  # C(8,2) + four strict orders within one open gap
    # Terminal algebra in Z[b,p]/(p^2-bp+1) by polynomial identity:
    # all equalities have degree < 10 in b per component, and are
    # linear in the three potential differences and the common mesh.
    def prod(*args):
        val=(1,0)
        for q in args: val=p.mul(val,q,b)
        return val
    def scale(k,q):
        return k*q[0],k*q[1]
    for b in range(4,15):
        A,B=(b-1,-1),(b,-1)
        gap=(b,-2)
        assert prod(gap,gap)==(b*b-4,0)
        assert prod(B,(1,-1))==A and prod(B,(0,1))==(1,0)
        for row,target in zip(T['fast'][1:],(A,B)):
            assert p.plus(scale(row[0],A),scale(row[1]*b+row[2],B))==prod(B,target)
        for x,y,z in product(bits,repeat=3):
            for delta,den in ((1,0),(0,1)):
                m=(delta-x*den,den)
                c=prod(m,(1,-y),(1,-z),B,gap)
                projected=p.plus(scale(-c[1],A),scale(c[0]+c[1],B))
                assert prod(projected,gap)==prod(m,(b*b-4,0),(A if y else B),(A if z else B))
    # Terminal runtime check with exact dyadic signs in a full-size
    # integer example; each sign/type combination, no floats.
    b=2**96
    den=8*b**26
    floor=(den*b-math.isqrt((b*b-4)*den**2)-1)//2
    rho={-1:floor-11,1:floor+12}
    for signs in product((-1,1),repeat=3):
        for a in product(bits,repeat=3):
            axes=tuple((s,x,den,den+s*(x*den-rho[s])) for s,x in zip(signs,a))
            (s,f),Q=p.terminal(b,den,rho,axes,True)
            assert s==1 and (f[0]==0)==(-1 not in signs)
            if f[0]:
                _,d,n1,n2=f
                # evaluate at w_A/w_B=1-p, clear one remaining lambda-p
                v=prod((n1+n2,-n1),(b,-2),*((0,1),)*d)
                expected=(0,0)
                for i,sign in enumerate(signs):
                    if sign<0:
                        expected=p.plus(expected,prod((b*b-4,0),(-rho[-1],den),(b,-1),
                                      *((1,-a[j]) for j in range(3) if j!=i)))
                assert v==expected and Q==den*(b*b-4)
    print('commands: 96 routes,',count,'symbolic split orders, 11 polynomial nodes, 64 dyadic terminal branches',flush=True)


def ports():
    # 0 is the reset, 1 the slice, 2 a free interior position,
    # 3 the reserve, 4 the last. No hidden index in the output.
    count=0
    for k in product(range(5),repeat=3):
        for axis in range(3):
            neighbour=tuple((val+(i==axis))%5 for i,val in enumerate(k))
            cut=k[axis]==4
            sent=p.port(k,axis,1,5,'L','overlap')
            other=p.port(neighbour,axis,-1,5,('R' if cut else 'L'),'overlap')
            assert sent==other==(k,neighbour,'overlap' if cut else 'L')
        for both,types in product(bits,product(bits,repeat=3)):
            for parent in [(m,s,(f,)) for m,s,f in product(bits,range(3),range(4))
                            if p.ROUTE[both,m,s,f,0]!=( -1,-1)]:
                out=p.visible(k,(1,1,1),types,'CSS',both,parent,(3,3,3))
                desired=parent[1:] if k==((3,3,3) if both else (0,0,0)) else (0,(0,))
                assert out==('CSS',tuple((a+1 if j==1 else 0) for j,a in zip(k,types)),desired)
                count+=1
    # Compare actual address decoding to expanded strings. These are
    # runtime regression tests in addition to the symbolic proofs.
    for f,word in [((0,),[]),((1,),[1]+[2]*14),((2,),[1]+[2]*15),
                   ((3,1,37,56),[1]*37+[2]*56)]:
        for s in range(3):
            for i in range(16**3):
                o=i%16,i//16%16,i//256
                v=p.outputs((s,f),(1,1,1),o,16,16)
                assert v==(T['slow'][s][i] if i<2 else 0,
                           (word[i-2] if 2<=i<len(word)+2 else 0,))
    for gates in product(bits,repeat=3):
        for o in ((0,0,0),(1,0,0),(2,0,0)):
            if not all(gates):
                assert p.outputs((2,(1,)),gates,o,16,16)==(0,(0,))
    print('interface:',count,'visible payload cases, 375 paired ports, 49152 expanded position examples',flush=True)

def chambers():
    assert T['erase']==[['rest','full',-1,1],['empty','full',-1,1]]
    # Displacements of an observer relative to the real reference.
    axes=list(p.CONTEXT)
    assert set(axes)=={(0,-1),(0,0),(0,1),(1,0)}
    n=0
    for context in product(axes,repeat=3):
        if all(a for a,d in context): continue  # lacks a free pin axis
        owner=tuple(delta for a,delta in context)
        for types in product(bits,repeat=3):
            for neighbour in product(bits,repeat=3):
                if any(types[i]!=neighbour[i] and owner[i]==0 for i in range(3)): continue
                for visible in product(bits,repeat=3):
                    if any(v>pair[0] for v,pair in zip(visible,context)): continue
                    reference=tuple((1+neighbour[i])*v for i,v in enumerate(visible))
                    copied=tuple((1+types[i])*v if p.CONTEXT[context[i]]==('offset',)
                                 else 0 for i,v in enumerate(visible))
                    assert copied==reference
                    for used,seen in product(bits,repeat=2):
                        keep,rp,rm,tp,tm=p.SWITCH[used,seen]
                        # At an invisible observer identify + and -.
                        # This also covers a missing reference in minus.
                        pos=('plus',reference)
                        neg=('minus',reference) if seen else pos
                        assert keep in bits and keep==1-used
                        out={}
                        def add(where,key,value):
                            token=where,key
                            out[token]=out.get(token,0)+value
                        zero=(0,0,0)
                        for key,real,move,want in ((pos,rp,tp,1),(neg,rm,tm,0)):
                            add(zero,key,real)
                            add(zero,key,-move)
                            add(owner,key,move)
                            add(owner,key,-want)
                        add(owner,('plus' if keep or not seen else 'minus',copied),1)
                        assert not any(out.values())
                        assert (rp,rm)==(used*seen,-used*seen)
                        n+=1
    # A local deletion at any given observer changes from the retained
    # suffix to its tail. Chains are checked at the two endpoints and
    # every internal junction as coefficients of an arbitrary window.
    for empty in bits:
        _,_,a,b=T['erase'][empty]
        assert (a,b)==(-1,1) and a+T['erase'][0][3]==0
    for bit,(left,right) in enumerate(T['path']):
        assert (left,right)==(0,1-bit)
        assert 2-len({left,right})==bit
        assert sorted([int(i==right) for i in bits])==[0,1]
    # For every ordered choice of retained checks on the two common
    # qubits and both singleton atoms, check restriction and path budget.
    q=((0,0,0),0)
    u=((1,0,0),0)
    atoms=sorted([(q[0],1,'X',(q,u)),(u[0],1,'Z',(q,u)),
                  (*q,'Q',()),(*u,'Q',())])
    for mask in range(1,16):
        patch=[a for i,a in enumerate(atoms) if mask>>i&1]
        pair=p.local_pair(min(patch),patch,1)
        for used in bits:
            (qs,rows),paths=p.chamber(pair,used)
            assert (qs,rows)==p.restrict(patch[used:])
            assert (not rows or qs=={q,u})
            assert len(qs)-len(rows)+sum(a==b for a,b in paths)==len(paths)
    # Independent exercise of the actual chamber allocator and emitter.
    # Extremal digits, all axis strata, arbitrary residue in each axis.
    h,rad=2**24,32
    point=h*3//4
    pitch=16*(rad+2)
    first=16*math.ceil(h/48)+pitch
    slots=(h//2-first)//pitch-1
    placements=0
    for fixed in product(bits,repeat=3):
        if all(fixed): continue
        dims=fixed.count(0)
        for phase in range(16):
            site=tuple((point+10*rad-phase if f else (phase+5*j)%16)
                       for j,f in enumerate(fixed))
            atom=(site,0,'Q',())
            for key in product((0,1,slots-1),repeat=dims):
                ordinal=sum(x*slots**j for j,x in enumerate(key))
                seq=iter(key)
                expected=tuple(a if b else first+next(seq)*pitch+a%16
                               for a,b in zip(site,fixed))
                assert all((x-y)%16==0 for x,y in zip(expected,site))
                for used in bits:
                    frag,adj=p.install((atom,),([atom] if used else []),h,point,rad,ordinal)
                    assert frag==((set() if used else {(expected,0)}),{})
                    assert adj==((0,1-used),)
                    placements+=1
    print('placement: all 7 strata, 16 residue phases and marginal digits,',placements,'installations',flush=True)
    # Reserved command has circuit halo in one owner. An observing
    # circuit has relative index -1..1, a read another -1..1 from it.
    for x in xyz:
        positions=[tuple(u+v for u,v in zip(x,y)) for y in xyz]
        assert positions.count((0,0,0))==1
        assert max(abs(t) for pos in positions for t in pos)<=2
    print('compensation:',n,'formal owner/observer cases, 30 restriction examples, 729 halo pairs',flush=True)

if __name__=='__main__':
    start()
    axes()
    commands()
    chambers()
    ports()
    body()
    cuts()
    motion()
    print('PASS: compensation interface only. Scope and lifting proof in the paper.')

