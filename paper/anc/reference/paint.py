"""Independent raster check. No import from the rule or coordinate engine."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json

def frame(square):
    global size,pitch,lanes,starts,solid,gap,tracks,sites,base
    size=square
    solid,gap,tracks=((240,41,[24,56,88,104,152,184,216]) if size==1967
                      else (48,9,[3,8,13,18,28,34,40]))
    pitch=solid+gap
    starts=list(range(solid//2,size,pitch))
    lanes=[i+gap//2 for i in starts]
    sites=set()
    for i in lanes:
        for x in range(2,size-2):
            for j in range(i-1,i+2):
                sites.add((j,x))
                sites.add((x,j))
    assert len(sites)==42*(size-4)-441
    # Full raster of static fields. All integers are little endian.
    region=[]
    for a in range(8):
        for k in range(solid):
            if a==0 and k<solid//2 or a==7 and k>=solid//2: continue
            region.append((a%7,k,0))
        if a!=7:
            region.extend((a,0,j+1) for j in range(gap))
    assert len(region)==size
    base=[]
    for y,(j,b,v) in enumerate(region):
        ypart=(4 if y==0 else 8 if y==size-1 else 0)+(v<<10)+((b==solid-1)<<17)
        row=bytearray()
        for x,(i,a,u) in enumerate(region):
            word=ypart+(1 if x==0 else 2 if x==size-1 else 0)+(u<<4)+((a==solid-1)<<16)
            if not (u or v):
                word+=((a+1)<<18)+((b+1)<<26)+((i+1)<<34)+((j+1)<<37)
            row.extend(word.to_bytes(9,'little'))
        base.append(row)
    codes={}
    for a in range(7):
        for b in range(7):
            table=tuple(1+((k*(a+1) if a!=6 else (pow(k,-1,7) if k else 0))+b)%7
                        for k in range(7))
            assert set(table)==set(range(1,8))
            for old in codes.values():
                assert table[:4]!=old[:4] and table[4:]!=old[4:]
            codes[a,b]=table
    for i,g in enumerate(starts):
        for j in range(8):
            for k,tr in enumerate(tracks):
                p=j*pitch-solid//2+tr
                if 0<=p<size:
                    for t in range(g,g+gap):
                        base[p][9*t+8]|=codes[(i+1)%7,j%7][k]<<2
                        base[t][9*p+8]|=codes[j%7,(i+1)%7][k]<<2

def record(out,name,series):
    first=next(series)
    n=1
    for h in series:
        assert h==first,(name,n)
        n+=1
    sha=sha256()
    for key in sorted(first):
        sha.update(key+first[key].to_bytes(4,'little'))
    out[name]=[n,first.total(),len(first),sha.hexdigest()]

def body(out):
    def run(x,y,count):
        img=[bytearray(row) for row in base]
        if x is not None:
            for i,u in enumerate(lanes):
                for row in img: row[9*u+5]|=1+(i==x)
        if y is not None:
            for j,v in enumerate(lanes):
                for t in range(5,9*size,9): img[v][t]|=(1+(j==y))<<2
        if count:
            for j,h in enumerate(lanes):
                state=j+1
                for k in range(size):
                    old=state
                    if k==lanes[x if y is None else y]:
                        state=state%7+1
                    if y is None:
                        a,b,shift=k,h,57
                    else:
                        a,b,shift=h,k,54
                    value=(state*64+old)<<shift
                    for m in (6,7,8):
                        img[b][a*9+m]|=(value>>(8*m))&255
        def read(a,b):
            lo,hi=9*a-9,9*a+18
            return bytes(img[b-1][lo:hi]+img[b][lo:hi]+img[b+1][lo:hi])
        return Counter(read(a,b) for a,b in sites)
    vals=range(6)
    record(out,'body idle',iter([run(None,None,False)]))
    for mode in ('V','H','CV','CH'):
        record(out,'body '+mode,(run(k,None,len(mode)==2) if 'V' in mode else
                                 run(None,k,len(mode)==2) for k in vals))
    record(out,'body X',(run(a,b,False) for a in vals for b in vals))
    for i,x in enumerate(starts):
        for j,y in enumerate(starts):
            for row in base[y:y+gap]:
                for a in range(x-1,x+gap):
                    row[9*a+8]|=(1+(i==j))<<5
    for same in (True,False):
        record(out,'body '+('E' if same else 'N'),
               (run(a,b,False) for a in vals for b in vals if (a==b)==same))

def cuts(out):
    # Paint separate six-by-five strips across the cut for each lane.
    for axis in range(2):
        for neg in ('K','0','P'):
            for pos in ['K','0','P']+list(map(str,range(1,64))):
                if 'K' in (neg,pos) and not set((neg,pos))<={'0','K'}: continue
                if pos.isdecimal() and pos!='0':
                    eligible=[a for a in range(6) if int(pos)&(1<<a)]
                elif 'P' in (neg,pos): eligible=list(range(6))
                else: eligible=[-1]
                def run(k,side):
                    c=Counter()
                    for i in range(7):
                        mat={}
                        for along in range(-3,3):
                            kind=neg if along<0 else pos
                            for across in range(-2,3):
                                field=(gap//2+1+across)<<(4+6*axis)
                                if along==0: field|=1<<(2-2*axis)
                                if along==-1: field|=2<<(2-2*axis)
                                if kind=='K':
                                    r=i+1 if along>=0 else (i+1)%7+1
                                    if along in (-1,0): field|=r<<(48+3*axis)
                                    if across==0: field|=(65*r)<<(54+3*axis)
                                elif kind!='0':
                                    if along==0 and kind!='P':
                                        field|=(1+(i in eligible))<<(44+2*axis)
                                    if not across:
                                        field|=(1+(k==i))<<(40+2*axis)
                                xy=(along,across) if axis else (across,along)
                                mat[xy]=field.to_bytes(9,'little')+bytes([int(along>=0)])
                        for a in range(-1,2):
                            for b in range(-2+2*side,2*side):
                                x,y=(b,a) if axis else (a,b)
                                c[b''.join(mat[u,v] for v in range(y-1,y+2)
                                           for u in range(x-1,x+2))]+=1
                    return c
                for j in range(2):
                    record(out,'cut %s %s %s %s'%(axis,neg,pos,j),(run(k,j) for k in eligible))

def layers(out):
    # A seven-row stencil can see at most one cut. Keep the leftmost
    # phase for each distinct stencil of address changes and flags.
    samples=list(range(5))+list(range(size-4,size))
    def run(i,y,points,circuit):
        x=lanes[i]
        active={(x,t,z) for z,t in points.items()}
        anchors=set()
        for a,b,_ in active:
            for dx in (-1,0,1):
                for dy in (-1,0,1):
                    anchors.add((a+dx,b+dy))
        off,on={},{}
        for z in (-1,0,1):
            for b in range(y-3,y+4):
                row=b%size
                for a in range(x-2,x+3):
                    val=4 if row==0 else 8 if row==size-1 else 0
                    if z==circuit:
                        val+=((gap//2+1+a-x)<<4)+((a==x)<<41)
                    tag=bytes([1+b//size])
                    off[a,b,z]=val.to_bytes(9,'little')+tag
                    if (a,b,z) in active: val+=1<<71
                    on[a,b,z]=val.to_bytes(9,'little')+tag
        return Counter(b''.join(layer[u,v,z] for layer in (off,on) for z in (-1,0,1)
                       for v in range(b-1,b+2) for u in range(a-1,a+2)) for a,b in anchors)
    for y in samples:
        for prev in (0,1):
            for nxt in (0,1):
                path={-1:y+prev,0:y,1:y-nxt}
                record(out,f'slab {y} {prev} {nxt}',(run(i,y,path,None) for i in range(7)))
    for sign in (1,-1):
        for k in range(3):
            path={sign*j:0 for j in range(-1,2) if j+k>=1}
            record(out,f'launch {sign*k} {sign}',(run(i,0,path,-sign*k) for i in range(7)))

if __name__=='__main__':
    ans={}
    for length in (399,1967):
        frame(length)
        result=ans[str(length)]={}
        body(result)
        cuts(result)
        layers(result)
        print(length,len(result),sum(r[0] for r in result.values()),flush=True)
    Path('paint.run.json').write_text(json.dumps(ans,indent=1,sort_keys=True)+'\n',encoding='utf-8')
