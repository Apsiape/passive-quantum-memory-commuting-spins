"""The actual reader source. Integers are little endian. This file runs
directly or through machine.Compiler. Constants are supplied by model.py.
Negative results signal rejection where specified. No shift on a negative
word except arithmetic compiled by the AP symbolic backend.
"""
def multiply(x,y):
    sign=(x<0)^(y<0)
    a=-x if x<0 else x
    b=-y if y<0 else y
    if a<b:
        z=b
        b=a
        a=z
    z=0
    while b:
        if b&1:
            z=z+a
        b=b>>1
        a=a<<1
    return -z if sign else z

def quotient(x,y):
    a=-x if x<0 else x
    b=y
    z=0
    while b<=a:
        b=b<<1
    while b>y:
        b=b>>1
        z=z<<1
        if a>=b:
            a=a-b
            z=z+1
    return -z-(a!=0) if x<0 else z

def remainder(x,y):
    return x-(x//y)*y

def low(x,w):
    return x&((1<<w)-1)

def get(x,i,w):
    return low(x>>(i*w),w)

def put(x,i,w,v):
    return x| (v<<(i*w))

def root(x):
    # Restoring square root, two input bits per step.
    bit=1
    while bit<=x:
        bit=bit<<2
    v=0
    while bit>1:
        bit=bit>>2
        if x>=v+bit:
            x=x-v-bit
            v=(v>>1)+bit
        else:
            v=v>>1
    return v

def base():
    return 1967<<(H+U+N+T+4)

def mesh(b):
    return 1<<(288+26*(H+U+N+T+4))

def density(b,d,sign):
    # Catalan through b^-25. The omitted tail times D is < 1.
    i=0
    a=0
    while i<13:
        c=get(CATALAN,i,20)
        a=a*b*b+c
        i=i+1
    # Cancel the common power of two before division.
    return ((a<<(288+H+U+N+T+4))//DEN)+sign*17

def axis_ok(f,d,minus,plus):
    a=f&1
    s=1-2*((f>>1)&1) if BOTH else SIGN
    u=low(f>>2,P)
    v=f>>(P+2)
    if ((f>>1)&1) & (1-BOTH):
        return 0
    if (u>(d<<1))|(v>(d<<1))|((1-BOTH)&(v!=0)):
        return 0
    if BOTH:
        return s*(a*d-(plus if s>0 else minus))>=v-u
    return 1

def terminal_bond(f,g,d,minus,plus):
    if BOTH:
        return (((f^g)&2)==0)&((f>>(P+2))==low(g>>2,P))
    return SIGN*((f&1)*d-(plus if SIGN>0 else minus))>=(g>>2)-(f>>2)

def terminal_ok(word):
    word=word>>1
    b=base()
    d=mesh(b)
    minus=density(b,d,-1)
    plus=density(b,d,1)
    i=0
    while i<3:
        j=0
        prev=0
        while j<SIDE:
            f=low(word,AX)
            word=word>>AX
            if not axis_ok(f,d,minus,plus):
                return 0
            if j:
                if not terminal_bond(prev,f,d,minus,plus):
                    return 0
            prev=f
            j=j+1
        i=i+1
    return word==0

def label(depth,a,b):
    if a+b==0:
        return 0
    if depth==0:
        return 1 if a else 2
    return 3+(depth<<2)+(a<<9)+(b<<(9+C))

def terminal_command(triple):
    if not BOTH:
        return 1
    b=base()
    d=mesh(b)
    i=0
    x=0
    y=0
    while i<3:
        f=get(triple,i,AX)
        if f&2:
            a=low(f>>2,P)-(f>>(2+P))-(f&1)*d
            c=d
            j=0
            while j<3:
                if (i!=j)&(get(triple,j,AX)&1):
                    q=a+c
                    c=c-a-b*c
                    a=q
                j=j+1
            x=x+a
            y=y+c
        i=i+1
    # multiply by (b-p)(b-2p) = b^2-2-bp
    a=x*(b*b-2)+b*y
    c=-b*x-2*y
    i=0
    x=-c
    y=a+c
    while i<64:
        a=x+y
        y=(b-2)*x+(b-1)*y
        x=a
        i=i+1
    return 1+(label(64,x,y)<<2)

def capacity(m,d):
    v=1
    while d:
        v=v*m
        d=d-1
    return v

def command_ok(cmd):
    slow=cmd&3
    f=cmd>>2
    if (slow==3)|((not BOTH)&(f!=0)):
        return 0
    if f<3:
        return 1
    d=low(f>>2,7)
    if ((f&3)!=3)|(d<1)|(d>64):
        return 0
    b=base()
    m=root(b*b*b*b*b)
    count=low(f>>9,C)+(f>>(9+C))
    return (count>0)&(count<=capacity(m,d))

def clip(x,z):
    return 0 if x<0 else (z if x>z else x)

def fast_child(f,i,b):
    if (f==0)|(i<0):
        return 0
    if f<3:
        return 1 if i==0 else (2 if i<b-2+f else 0)
    m=root(b*b*b*b*b)
    if i>=m:
        return 0
    d=low(f>>2,7)-1
    a=low(f>>9,C)
    c=f>>(9+C)
    z=capacity(m,d)
    x=clip(a-i*z,z)
    y=clip(a+c-i*z,z)
    return label(d,x,y-x)

def emit_label(cmd,enabled,rank):
    if (not enabled)|(cmd==0):
        return 0
    if rank<2:
        s=cmd&3
        if s==2:
            return 1
        return 2 if (s==1)&(rank==0) else 0
    return fast_child(cmd>>2,rank-2,base())<<2

# Coordinates of local CSS records. Lexicographic x,y,z, centre at MID.
def step(i):
    return 1<<((2-i)*L)

def position(x,y,z):
    return MID+(x<<(2*L))+(y<<L)+z

def coord(p,i):
    return low(p>>((2-i)*L),L)-(1<<(L-1))

def inside(p,r):
    i=0
    while i<3:
        a=coord(p,i)
        if (a< -r)|(a>r):
            return 0
        i=i+1
    return 1

def delta(dx,dy,dz):
    return (dx+1)*9+(dy+1)*3+dz+1

def displacement(d):
    return position(d//9-1,(d//3)%3-1,d%3-1)-MID

def shift_ref(p,v):
    return ((p+displacement((v-1)>>14))<<14)+low(v-1,14)

def ref(p,k):
    q=k>>14
    code=delta(coord(q,0)-coord(p,0),coord(q,1)-coord(p,1),coord(q,2)-coord(p,2))
    return 1+(code<<14)+low(k,14)

# Sparse sorted stream, low record first. key = (position, slot).
# payload low 256 bits: kind 1=X 2=Q 3=Z + 20-bit references.
# Optional top 12 bits of each record contain work residues only.
def key(q):
    return low(q>>256,KEY)

def row(q):
    return low(q,256)

def record(k,f,res):
    return f+(k<<256)+(res<<(256+KEY))

def prepend(a,r):
    return (a<<REC)+r

def reverse(a):
    b=0
    while a:
        b=prepend(b,low(a,REC))
        a=a>>REC
    return b

def find(a,k):
    while a:
        if key(a)==k:
            return low(a,REC)
        if key(a)>k:
            break
        a=a>>REC
    return 0

def links(q,k):
    v=row(q)>>2
    while v:
        if shift_ref(key(q)>>14,low(v,20))==k:
            return 1
        v=v>>20
    return 0

def css(a,r,internal):
    # Complete rows. A missing target OUTSIDE the patch is allowed.
    # internal admits work residues and slot holes.
    old=-1
    u=a
    while u:
        q=low(u,REC)
        u=u>>REC
        k=key(q)
        p=k>>14
        name=q&3
        if (k<=old)|(not inside(p,r))|(name==0):
            return 0
        if not internal:
            if (q>>(256+KEY))|(low(k,14)!=(low(old,14)+1 if (old>=0)&(low(old,KEY)>>14==p) else 0)):
                return 0
        old=k
        v=row(q)>>2
        if ((name==2)&(v!=0))|(v>>240):
            return 0
        last=0
        while v:
            t=low(v,20)
            if (t<=last)|(t>(27<<14)):
                return 0
            last=t
            j=shift_ref(p,t)
            if (internal!=2)&inside(j>>14,r)&((find(a,j)&3)!=2):
                return 0
            degree=0
            z=a
            while z:
                if ((z&3)==name)&links(z,j):
                    degree=degree+1
                z=z>>REC
            if degree>10:
                return 0
            v=v>>20
        if name==1:
            z=a
            while z:
                if (z&3)==3:
                    v=row(q)>>2
                    count=0
                    while v:
                        count=count+links(z,shift_ref(p,low(v,20)))
                        v=v>>20
                    if (count!=0)&(count!=2):
                        return 0
                z=z>>REC
    return 1

def residues(p,basecol):
    i=0
    v=0
    while i<3:
        v=put(v,i,4,(get(basecol,i,4)+coord(p,i))&15)
        i=i+1
    return v

def rebase(a,center,r,basecol,drop):
    out=0
    while a:
        q=low(a,REC)
        a=a>>REC
        pos=(key(q)>>14)-center+MID
        if not inside(pos,r):
            continue
        skip=0
        if drop:
            z=row(q)>>2
            while z:
                if not inside(shift_ref(pos,low(z,20))>>14,r):
                    skip=1
                z=z>>20
        if not skip:
            color=(q>>(256+KEY)) if basecol<0 else residues(pos,basecol)
            out=prepend(out,record((pos<<14)+low(key(q),14),row(q),color))
    return reverse(out)


# Carrier geometry. In stage 2 a unit of comparison is a 1967*T box.
# edge holds capped distances to its ends. No horizontal lane coordinate.
def working(k,stage):
    return 4-k if stage==2 else k

def above(a,q,t,stage):
    if key(q)==key(t):
        return 1
    x=working(q&3,stage)
    z=working(t&3,stage)
    if x>=z:
        return 0
    if x==2:
        return links(t,key(q))
    if z==2:
        return links(q,key(t))
    v=row(q)>>2
    while v:
        if links(t,shift_ref(key(q)>>14,low(v,20))):
            return 1
        v=v>>20
    return 0

def colour(q,stage):
    x=((working(q&3,stage)-1)<<14)+low(key(q),14)
    i=0
    while i<3:
        x=17*x+get(q>>(KEY+256),i,4)
        i=i+1
    return x

def local_coord(point,edge,i,off,stage):
    x=get(point,i,G)
    if stage!=2:
        return x+off
    ends=get(edge,i,4)
    return x+(off>(ends>>2))-(-off>(ends&3))

def geometry(a,q,point,edge,off,stage):
    # three masks: within hull, successor also within hull, pinned
    power=H if stage==0 else (U if stage==1 else N)
    width=1 if stage==0 else 1<<(power-30)
    result=0
    i=0
    while i<3:
        dx=coord(off,i)
        x=local_coord(point,edge,i,dx,stage)
        y=local_coord(point,edge,i,dx+1,stage)
        lower=0
        upper=0
        upper_y=0
        pinned=0
        z=a
        while z:
            t=low(z,REC)
            z=z>>REC
            if above(a,q,t,stage):
                left=(coord(key(t)>>14,i)<<power)+width*colour(t,stage)
                right=left+width
                lower=lower|(left<=x)
                upper=upper|(x<right)
                upper_y=upper_y|(y<right)
                pinned=pinned|((left<=x)&(x<right))
        result=result+(((lower&upper)+(upper_y<<3)+(pinned<<6))<<i)
        i=i+1
    return result

def count3(d):
    return (d&1)+((d>>1)&1)+((d>>2)&1)

def shape(geo,kind,d):
    return ((geo&7)==7)&(((geo>>3)&d)==d)&(count3((geo>>6)&(7^d))>=kind)

def group(a,point,edge,off,stage):
    z=a
    items=0
    while z:
        q=low(z,REC)
        z=z>>REC
        geo=geometry(a,q,point,edge,off,stage)
        if (geo&7)!=7:
            continue
        j=0
        while j<7:
            # lexical tuple order (), (0), (0,1), (0,2), (1), (1,2), (2)
            d=get(0x4625310,j,4)
            if shape(geo,working(q&3,stage),d):
                items=prepend(items,(key(q)<<3)+d)
            j=j+1
    return reverse(items)

def role(kind,d):
    if kind==1:
        return 1 if d==0 else (2 if count3(d)==1 else 3)
    return 2 if (kind==2)&(d==0) else 3

def incident(q,d,t,f,i,sign,stage):
    # Check (q,d), candidate bit (t,f) displaced by sign on axis i.
    x=working(q&3,stage)
    y=working(t&3,stage)
    if role(y,f)!=2:
        return 0
    if x==1:
        if not d:
            if y==1:
                return (key(t)==key(q))&((sign==0)|((sign<0)&(f==(1<<i))))
            return (sign==0)&links(q,key(t))
        if (key(t)!=key(q))|((d&f)!=f):
            return 0
        return (sign==0)|((sign>0)&((d^f)==(1<<i)))
    if x==2:
        if y==2:
            return (key(t)==key(q))&((sign==0)|((sign>0)&(d==(1<<i))))
        return (sign==0)&(d==f)&links(t,key(q))
    return (sign==0)&(y==2)&links(q,key(t))

def half(a,point,edge,stage):
    center=group(a,point,edge,MID,stage)
    z=center
    out=0
    slot=0
    while z:
        item=low(z,REC)
        z=z>>REC
        q=find(a,item>>3)
        d=item&7
        kind=role(working(q&3,stage),d)
        if slot>=16384:
            return -1
        bits=0
        if kind!=2:
            # Ascending reference order: -x,-y,-z,0,+z,+y,+x
            j=0
            count=0
            while j<7:
                i=j if j<3 else (6-j if j>3 else 0)
                sign=(j>3)-(j<3)
                p=MID+sign*step(i)
                g=center if sign==0 else group(a,point,edge,p,stage)
                n=0
                while g:
                    v=low(g,REC)
                    g=g>>REC
                    t=find(a,v>>3)
                    if incident(q,d,t,v&7,i,sign,stage):
                        if (count>=12)|(n>=16384):
                            return -1
                        bits=put(bits,count,20,ref(MID,(p<<14)+n))
                        count=count+1
                    n=n+1
                j=j+1
        out=prepend(out,record((MID<<14)+slot,working(kind,stage)+(bits<<2),0))
        slot=slot+1
    return reverse(out)

def attach(reversed_stream,site,pos):
    while site:
        q=low(site,REC)
        site=site>>REC
        reversed_stream=prepend(reversed_stream,record((pos<<14)+low(key(q),14),row(q),0))
    return reversed_stream

def add_free(a):
    v=a
    n=0
    while v:
        v=v>>REC
        n=n+1
    if n>=16384:
        return -1
    return a+(record((MID<<14)+n,2,0)<<(n*REC))

def move3(v,i,delta,power):
    old=get(v,i,G)
    return v+((low(old+delta,power)-old)<<(G*i))

def shift3(a,b,power):
    i=0
    x=0
    while i<3:
        x=put(x,i,G,low(get(a,i,G)+coord(b,i),power))
        i=i+1
    return x

def unpack_pos(index,r):
    m=2*r+1
    return position(index//(m*m)-r,(index//m)%m-r,index%m-r)

def fold_res(point):
    i=0
    c=0
    while i<3:
        c=put(c,i,4,get(point,i,G)&15)
        i=i+1
    return c

def axis_const(x):
    return x+(x<<G)+(x<<(G+G))


# Sparse real layer. v in [0,h)^3, owner in the parent chart.
def real_site(a,owner,v):
    if not a:
        return 0
    i=0
    pin=0
    while i<3:
        pin=pin|(get(v,i,G)<(1<<28))
        i=i+1
    if not pin:
        return 0
    return half(rebase(a,owner,6,-1,1),v,0,0)

def carry(v,off,power):
    i=0
    p=MID
    while i<3:
        x=get(v,i,G)+coord(off,i)
        p=p+((x>=(1<<power))-(x<0))*step(i)
        i=i+1
    return p

def suffix(a,v,first):
    if not a:
        return 0
    r=2*D
    size=4*D+1
    stop=size*size*size
    j=stop//2
    out=0
    while j<stop:
        p=unpack_pos(j,r)
        site=real_site(a,carry(v,p,H),shift3(v,p,H))
        if site<0:
            return -1
        while site:
            q=low(site,REC)
            site=site>>REC
            k=(p<<14)+low(key(q),14)
            if k>=first:
                out=prepend(out,record(k,row(q),0))
        j=j+1
    return reverse(out)

def ensure(a,k):
    z=0
    while a:
        if key(a)==k:
            if (a&3)!=2:
                return -1
            break
        if key(a)>k:
            break
        z=prepend(z,low(a,REC))
        a=a>>REC
    if (not a)|(key(a)!=k):
        a=prepend(a,record(k,2,0))
    while z:
        a=prepend(a,low(z,REC))
        z=z>>REC
    return a

def restrict(a):
    z=a
    while z:
        q=low(z,REC)
        z=z>>REC
        v=row(q)>>2
        while v:
            a=ensure(a,shift_ref(key(q)>>14,low(v,20)))
            if a<0:
                return -1
            v=v>>20
    return a

def nqubits(a):
    n=0
    while a:
        n=n+((a&3)==2)
        a=a>>REC
    return n

def rank(a,kind):
    size=nqubits(a)
    z=a
    pivots=0
    n=0
    while z:
        q=low(z,REC)
        z=z>>REC
        if (q&3)!=kind:
            continue
        b=a
        v=0
        while b:
            if (b&3)==2:
                v=(v<<1)+links(q,key(b))
            b=b>>REC
        while v:
            j=0
            while (v>>j)>1:
                j=j+1
            t=get(pivots,j,size)
            if t:
                v=v^t
            else:
                pivots=put(pivots,j,size,v)
                n=n+1
                break
    return n

def logical(a):
    return nqubits(a)-rank(a,1)-rank(a,3)

def stratum(v):
    i=0
    fixed=0
    center=3<<(H-2)
    while i<3:
        d=get(v,i,G)-center
        if (d>= -10*D)&(d<=10*D):
            fixed=fixed|(1<<i)
        i=i+1
    return fixed

def ordinal(ticket,v,mask):
    # Exactly one field for each nonpivot axis. Fixed ones use 9 bits.
    pivot=0
    while pivot<3:
        if get(v,pivot,G)<(1<<28):
            break
        pivot=pivot+1
    if (pivot==3)|(mask!=stratum(v)):
        return -1
    num=0
    i=2
    while i>=0:
        if i!=pivot:
            if (mask>>i)&1:
                num=(num<<9)+get(v,i,G)-(3<<(H-2))+10*D
            else:
                num=(num<<H)+get(v,i,G)
        i=i-1
    return (((num<<30)+(get(v,pivot,G)<<2)+pivot)<<CAT)+ticket

def reference(num,mask):
    hi=num>>CAT
    pivot=hi&3
    if (pivot==3)|((mask>>pivot)&1):
        return -1
    v=put(0,pivot,G,low(hi>>2,28))
    hi=hi>>30
    i=0
    while i<3:
        if i!=pivot:
            if (mask>>i)&1:
                v=put(v,i,G,(3<<(H-2))-10*D+low(hi,9))
                hi=hi>>9
            else:
                v=put(v,i,G,low(hi,H))
                hi=hi>>H
        i=i+1
    if ordinal(low(num,CAT),v,mask)!=num:
        return -1
    return v

def placement(num,mask,v):
    i=0
    site=0
    while i<3:
        if (mask>>i)&1:
            x=get(v,i,G)
        else:
            x=(3<<(H-3))+512+(low(num,H-13)<<9)+(get(v,i,G)&15)
            num=num>>(H-13)
        site=put(site,i,G,x)
        i=i+1
    return -1 if num else site

def path_origin(num,mask,j):
    num=(num<<43)+(mask<<40)+j
    i=0
    site=0
    while i<3:
        x=(9<<(H-4))+4096+(low(num,H-17)<<12)
        num=num>>(H-17)
        site=put(site,i,G,x)
        i=i+1
    return -1 if num else site

def path_site(x,y,z,pin):
    if (z!=0)|((y!=0)&(y!=512))|(x<0)|(x>512):
        return 0
    k=MID<<14
    site=record(k,2,0)
    here=ref(MID,k)
    if x<512:
        right=ref(MID,k+(step(0)<<14))
        site=site+(record(k+1,3+((here+(right<<20))<<2),0)<<REC)
    if ((x==0)&(y==0))|((x==512)&((y==0)==pin)):
        n=2 if x==0 else 1
        site=site+(record(k+n,3+(here<<2),0)<<(n*REC))
    return site

def ticket_ok(ticket):
    if (not ticket)|((key(ticket)>>14)!=MID):
        return 0
    q=ticket
    while q:
        if low(q,REC)>>(KEY+256):
            return 0
        q=q>>REC
    return css(ticket,2*D,2)

def switch(a,v,ticket):
    real=suffix(a,v,key(ticket))
    if real<0:
        return -1
    return restrict(ticket>>REC if real==ticket else ticket)

def chamber_site(a,point):
    # Inverse lookup. Negative results signal failure, zero is an empty site.
    path=1
    mask=0
    i=0
    while i<3:
        x=get(point,i,G)
        path=path&(x>=(9<<(H-4)))&(x<(5<<(H-3)))
        d=x-(3<<(H-2))
        if (d>= -13*D)&(d<=13*D):
            mask=mask|(1<<i)
        i=i+1
    u=0
    i=2
    while i>=0:
        x=get(point,i,G)
        if path:
            d=x-(9<<(H-4))-4096
            if d<0:
                return 0
            if (d>>12)>=(1<<(H-17)):
                return 0
            u=(u<<(H-17))+(d>>12)
        elif not ((mask>>i)&1):
            d=x-(3<<(H-3))-512+128
            if d<0:
                return 0
            if (d>>9)>=(1<<(H-13)):
                return 0
            u=(u<<(H-13))+(d>>9)
        i=i-1
    if path:
        j=low(u,40)
        mask=low(u>>40,3)
        u=u>>43
    if mask==7:
        return 0
    ticket=low(u,CAT)
    if not ticket_ok(ticket):
        return 0
    v=reference(u,mask)
    if v<0:
        return 0
    plus=restrict(ticket)
    if plus<0:
        return 0
    data=switch(a,v,ticket)
    if data<0:
        return -1
    if path:
        cap=nqubits(plus)
        if j>=cap:
            return 0
        z=path_origin(u,mask,j)
        return path_site(get(point,0,G)-get(z,0,G),get(point,1,G)-get(z,1,G),get(point,2,G)-get(z,2,G),j<cap-logical(data))
    dest=placement(u,mask,v)
    i=0
    p=MID
    while i<3:
        d=get(point,i,G)-get(dest,i,G)
        if (d< -2*D-1)|(d>2*D+1):
            return 0
        p=p+d*step(i)
        i=i+1
    return rebase(data,p,0,-1,0)

def virtual_window(a,owner,v):
    # Chambers are strictly interior, so references use the central owner.
    out=0
    i=0
    while i<2197:
        p=unpack_pos(i,6)
        w=shift3(v,p,H)
        z=owner+carry(v,p,H)-MID
        site=real_site(a,z,w)
        if site<0:
            return -1
        if (not site)&(z==MID):
            site=chamber_site(a,w)
            if site<0:
                return -1
        out=attach(out,site,p)
        i=i+1
    return rebase(reverse(out),MID,6,fold_res(v),1)

def make_e(a,index):
    # Intermediate relative patch. A terminal has no real atoms, but
    # still sees chambers. Fast path for entirely clear terminal regions.
    v=0
    u=0
    isolated=1
    scan=a
    while scan:
        if (scan&3)!=2:
            isolated=0
            break
        scan=scan>>REC
    i=0
    while i<3:
        x=get(index,i,G)
        u=put(u,i,G,low(x,U))
        v=put(v,i,G,x>>U)
        if ((x>>U)<(1<<(H-2)))|((x>>U)>(13<<(H-4))):
            if (not a)|(isolated&(((x>>U)<(1<<25))|((x>>U)>(1<<28)))):
                return 0
        i=i+1
    j=0
    m=2*ER+1
    out=0
    old=-1
    window=0
    while j<m*m*m:
        p=unpack_pos(j,ER)
        center=carry(u,p,U)
        if center!=old:
            window=virtual_window(a,carry(v,center,H),shift3(v,center,H))
            if window<0:
                return -1
            old=center
        if window:
            site=half(window,shift3(u,p,U),0,1)
            if site<0:
                return -1
            out=attach(out,site,p)
        j=j+1
    return reverse(out)


# Physical letter. Terminal: tag 1 followed by three axial strings.
# Active: tag 0, three (j,offset) at the low corner, then just the
# distinct raw records in the union of reports. Centre first.
def e_field(vis):
    return vis>>HEAD

def extent(rec):
    return A+HEAD+low(rec>>(A+HEAD-64),64)*REC

def make_visible(e,res,flags,cmd):
    z=e
    n=0
    while z:
        n=n+1
        z=z>>REC
    return flags+(res<<6)+(cmd<<18)+(n<<(HEAD-64))+(e<<HEAD)

def raw_ok(rec):
    vis=rec>>A
    i=0
    while i<3:
        if get(vis,i,2)==3:
            return 0
        i=i+1
    if not command_ok(low(vis>>18,CMD)):
        return 0
    e=e_field(vis)
    if e:
        if not css(e,ER,0):
            return 0
    if make_visible(e,low(vis>>6,12),low(vis,6),low(vis>>18,CMD))!=vis:
        return 0
    return raw(vis,low(rec,A),0,4)

def outer(rec,i,end):
    if i==2:
        return low(rec>>(2*N),N+11)==((1967<<N)-1 if end else 0)
    return low(rec>>(3*N+11+2*i+end),1)&(get(rec,i,N)==((1<<N)-1 if end else 0))

def raw_bond(a,b,d):
    if not raw(a>>A,low(a,A),low(b,A),d):
        return 0
    if d==3:
        return 1
    if not outer(a,d,1):
        return (a>>A)==(b>>A)
    i=0
    while i<3:
        if i!=d:
            if get(a>>A,i,2)!=get(b>>A,i,2):
                return 0
        i=i+1
    return 1

def axial(rec,i,j,o):
    f=get(rec>>A,i,2)
    last=outer(rec,i,1)
    w=(1<<T)-((f==2)&last&(j==15))
    if (o<0)|(o>=w):
        return -1
    typ=(f!=0)&last&(j==0)&(o==0)
    gate=outer(rec,i,0)&(j==0)
    return (w<<2)+(gate<<1)+typ

def header_axis(start,i):
    return get(start,i,T+4)

def used_dirs(start,center,short):
    # short = -1 full letter, otherwise axis having one fewer site
    choices=0
    i=0
    while i<3:
        h=header_axis(start,i)
        data=axial(center,i,h&15,h>>4)
        if data<0:
            return 0
        m=((h>>4)+SIDE-1-(i==short))>=(data>>2)
        options=2+((h&15)<2)+(((h&15)+2+m>=16)<<2)
        choices=put(choices,i,3,options)
        i=i+1
    mask=0
    j=0
    while j<27:
        if choices&(1<<(j//9)):
            if (choices>>(3+((j//3)%3)))&1:
                if (choices>>(6+(j%3)))&1:
                    mask=mask|(1<<j)
        j=j+1
    return mask

def order(j):
    return 13 if j==0 else (j-1 if j<=13 else j)

def raw_at(data,mask,d):
    if d==13:
        return low(data,extent(data))
    j=0
    while j<27:
        v=order(j)
        if (mask>>v)&1:
            if extent(data)>A+HEAD+MAXE*REC:
                return -1
            if v==d:
                return low(data,extent(data))
            data=data>>extent(data)
        j=j+1
    return -1

def chart_ok(start,data):
    if extent(data)>A+HEAD+MAXE*REC:
        return 0
    center=low(data,extent(data))
    mask=used_dirs(start,center,-1)
    if not mask:
        return 0
    rest=data
    j=0
    while j<27:
        d=order(j)
        j=j+1
        if not ((mask>>d)&1):
            continue
        size=extent(rest)
        if size>A+HEAD+MAXE*REC:
            return 0
        a=low(rest,size)
        rest=rest>>size
        if not raw_ok(a):
            return 0
        i=0
        while i<4:
            q=9 if i==0 else (3 if i==1 else (1 if i==2 else -2))
            # axis 3 means (0,-1,1). It is not a straight z test.
            ok=((d//q)%3<2) if i<3 else (((d//3)%3>0)&(d%3<2))
            if ok:
                if (mask>>(d+q))&1:
                    b=raw_at(data,mask,d+q)
                    if b<0:
                        return 0
                    if not raw_bond(a,b,i):
                        return 0
            i=i+1
    return rest==0

def advance(start,center,off):
    new=0
    change=MID
    i=0
    while i<3:
        h=header_axis(start,i)
        j=h&15
        o=h>>4
        width=axial(center,i,j,o)>>2
        o=o+coord(off,i)
        if o>=width:
            j=j+1
            o=o-width
            if j==16:
                change=change+step(i)
                j=0
        new=put(new,i,T+4,j+(o<<4))
        i=i+1
    return new+((change-MID)<<START)

def select_record(data,mask,off):
    d=delta(coord(off,0),coord(off,1),coord(off,2))
    return raw_at(data,mask,d)

def height_box(height):
    return height//1967

def last_step(rec,start):
    vis=rec>>A
    e=e_field(vis)
    if not e:
        return 0
    a=rebase(e,MID,6,low(vis>>6,12),1)
    if not a:
        return 0
    i=0
    edge=0
    point=0
    while i<3:
        h=header_axis(start,i)
        j=h&15
        o=h>>4
        w=axial(rec,i,j,o)>>2
        if i<2:
            x=get(rec,i,N)
            front=low(rec>>(3*N+11+2*i),1)
            back=low(rec>>(3*N+12+2*i),1)
        else:
            height=low(rec>>(2*N),N+11)
            x=height_box(height)
            front=(height%1967)==0
            back=(height%1967)==1966
        l=clip(o,2) if front&(j==0) else 2
        r=clip(w-1-o,2) if back&(j==15) else 2
        point=put(point,i,G,x)
        edge=put(edge,i,4,l+(r<<2))
        i=i+1
    return half(a,point,edge,2)

def basic(start,rec):
    typ=0
    gate=1
    res=0
    rank_index=0
    i=0
    while i<3:
        h=header_axis(start,i)
        a=axial(rec,i,h&15,h>>4)
        if a<0:
            return -1
        typ=typ+((a&1)<<i)
        res=put(res,i,4,(h>>4)&15)
        gate=gate&((a>>1)&1)
        rank_index=put(rank_index,i,T,h>>4)
        i=i+1
    cmd=emit_label(low(rec>>(A+18),CMD),gate,rank_index)
    q=last_step(rec,start)
    if q<0:
        return -1
    q=add_free(q)
    if q<0:
        return -1
    return typ+(res<<3)+(cmd<<15)+(q<<(15+CMD))

def basic_at(word,p):
    start=low(word>>1,START)
    data=word>>(1+START)
    center=low(data,extent(data))
    mask=used_dirs(start,center,-1)
    off=p+R*(step(0)+step(1)+1)
    w=advance(start,center,off)
    return basic(low(w,START),select_record(data,mask,MID+(w>>START)))

def active_patch(word):
    if not chart_ok(low(word>>1,START),word>>(1+START)):
        return -1
    j=0
    a=0
    while j<SIDE*SIDE*SIDE:
        p=unpack_pos(j,R)
        v=basic_at(word,p)
        if v<0:
            return -1
        z=v>>(15+CMD)
        while z:
            q=low(z,REC)
            z=z>>REC
            a=prepend(a,record((p<<14)+low(key(q),14),row(q),low(v>>3,12)))
        j=j+1
    a=reverse(a)
    return a if css(a,R,1) else -1

def valid(word):
    if word&1:
        return terminal_ok(word)
    return active_patch(word)>=0

def crop(word,i,positive):
    # A positive face deletes the LOW layer. Output is the canonical strip.
    if word&1:
        out=1
        count=1
        word=word>>1
        j=0
        while j<3:
            run=low(word,SIDE*AX)
            word=word>>(SIDE*AX)
            if j==i:
                run=low(run>>(positive*AX),(SIDE-1)*AX)
            out=out+(run<<count)
            count=count+(SIDE-(i==j))*AX
            j=j+1
        return out
    start=low(word>>1,START)
    data=word>>(1+START)
    center=low(data,extent(data))
    mask=used_dirs(start,center,-1)
    w=advance(start,center,MID+positive*step(i))
    start=low(w,START)
    pos=MID+(w>>START)
    center=select_record(data,mask,pos)
    want=used_dirs(start,center,i)
    count=START+1
    out=start<<1
    j=0
    while j<27:
        d=order(j)
        if (want>>d)&1:
            v=select_record(data,mask,pos+displacement(d))
            out=out+(v<<count)
            count=count+extent(v)
        j=j+1
    return out

def bond(i,a,b):
    return crop(a,i,1)==crop(b,i,0)

def face(index,word,i,positive):
    lo=index if positive else move3(index,i,-1,H+U)
    hi=move3(lo,i,1,H+U)
    value=word if get(hi,i,G)!=0 else crop(word,i,positive)
    return lo+(hi<<(3*G))+(value<<(6*G))

def terminal_center(word):
    i=0
    triple=0
    while i<3:
        triple=put(triple,i,AX,get(word>>1,i*SIDE+R,AX))
        i=i+1
    return triple

def flags_for(index,types):
    target=(3<<(H+U-2))+(1<<(U-1))
    flags=0
    i=0
    while i<3:
        if get(index,i,G)==target:
            flags=put(flags,i,2,1+((types>>i)&1))
        i=i+1
    return flags

def visible(index,word,patch):
    flags=0
    types=0
    if word&1:
        triple=terminal_center(word)
        i=0
        while i<3:
            types=types+((get(triple,i,AX)&1)<<i)
            i=i+1
        cmd=terminal_command(triple)
    else:
        center=basic_at(word,MID)
        types=center&7
        cmd=low(center>>15,CMD)
    where=axis_const((7<<(H+U-3))+(1<<(U-1))) if BOTH else 0
    e=make_e(patch,index)
    if e<0:
        return -1
    return make_visible(e,fold_res(index),flags_for(index,types),cmd if index==where else 0)

def verify(proposal):
    index=low(proposal,3*G)
    word=proposal>>(3*G)
    i=0
    while i<3:
        if get(index,i,G)>>(H+U):
            return 0
        i=i+1
    patch=0
    if word&1:
        if not terminal_ok(word):
            return 0
    else:
        patch=active_patch(word)
        if patch<0:
            return 0
    v=visible(index,word,patch)
    if v<0:
        return 0
    store(2,v)
    store(3,face(index,word,0,0))
    store(4,face(index,word,0,1))
    store(5,face(index,word,1,0))
    store(6,face(index,word,1,1))
    store(7,face(index,word,2,0))
    store(8,face(index,word,2,1))
    return 1

