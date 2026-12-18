"""Random access to the exact gate list and face relation at arbitrary radius.
Only integers of order log(radius) bits and one constant-size group of
instructions are needed for a query. Opcodes use the order in the paper.
"""
class Layout:
    def __init__(self,R):
        if R<1: raise ValueError("positive overlap radius required")
        self.m=2*R+1
        self.N=self.m**3
        self.start=4*self.N
        self.end=self.before(self.N)
        self.accept=self.end+1
        self.out=self.end+2
        self.size=self.end+3
        assert self.size==107*self.N+27*(self.m-1)*self.m**2+19

    def before(self,k):
        # Number of valid outgoing positive bonds in the first k sites:
        # for axis stride d there are (m-1)d such sites per complete cycle.
        e=0
        for d in (self.m**2,self.m,1):
            a,r=divmod(k,self.m*d)
            e+=a*(self.m-1)*d+min(r,(self.m-1)*d)
        return self.start+17+103*k-int(k>0)+9*e

    def port(self,i,left,right):
        if not (0<=right<self.start and 0<=left<self.start): return False
        d=self.m**(2-i)
        return left==right+4*d and (right//4//d)%self.m!=self.m-1

    def gate(self,z):
        if z<self.start or z>=self.size: return None
        if z==self.start: return (1,0,0)
        if z<self.start+17: return (2,z-1,0)
        if z>=self.end:
            full=self.before(self.N-1)+2
            return ((9,full,0),(4,self.end-1,self.end),(10,full,0))[z-self.end]
        lo,hi=0,self.N
        while hi-lo>1:
            k=(lo+hi)//2
            if self.before(k)<=z: lo=k
            else: hi=k
        j=lo
        addr=self.before(j)
        p=4*j
        group=[]
        def add(t,a=0,b=0):
            group.append((t,a,b))
            return addr+len(group)-1
        def bits(seq):
            a=self.start
            for v in seq: a=add(6,a,v)
            return a
        prev=addr-1 if j else self.start+1
        status=add(4,prev,add(8,p))
        if j: add(7,self.before(j-1)+2 if j>1 else 0,p)
        selector=add(12,p)
        for t in range(1,17):
            enable=add(3,selector,self.start+t)
            equal=add(3,add(t,p+1,p+2),p+3)
            status=add(4,status,add(5,enable,equal))
        X,Y,Z=p+1,p+2,p+3
        mask=bits([add(3,X,self.start),add(3,Y,self.start),add(3,Z,self.start),
                   add(3,X,Y),add(3,Y,Z),add(3,Z,X),add(3,X,self.start+1),
                   add(3,X,add(11,p))])
        status=add(4,status,add(13,p,mask))
        for i,d in enumerate((self.m**2,self.m,1)):
            if j//d%self.m==self.m-1: continue
            q=p+4*d
            a,b=((2,3),(3,1),(1,2))[i]
            mask=bits([add(3,p+a,q+a),add(3,p+b,q+b),add(3,p+a,q+b)])
            status=add(4,status,add(14+i,add(7,p,q),mask))
        assert addr+len(group)==self.before(j+1)
        return group[z-addr]

    def selector(self,x,y,z):
        gate=self.gate(z)
        return gate[0] if gate and gate[1:]==(x,y) else 0

if __name__=="__main__":
    from runpy import run_path
    from pathlib import Path
    g=run_path(str(Path(__file__).with_name("planes.py")))
    class Layer:
        b=1<<24
    for r in (1,2,3):
        A=Layout(r)
        C=g["Circuit"](r,Layer())
        assert (A.size,A.accept,A.out)==(C.size,C.accept,C.out)
        for z,(name,x,y) in enumerate(C.gates,A.start):
            assert A.gate(z)==(1+g["OPS"].index(name),x,y)
        for i,S in enumerate(C.faces):
            assert len(S)==4*(A.m-1)*A.m**2
            assert all(A.port(i,x,y) for x,y in S)
        print("radius",r,"gates",C.size-A.start)
    A=Layout(1<<512)
    for k in (0,1,A.m-1,A.m,A.m**2,A.N//2,A.N-1):
        for z in (A.before(k),A.before(k+1)-1):
            t,x,y=A.gate(z)
            assert 0<=x<z and 0<=y<z and A.selector(x,y,z)==t
    print("large address bit length",A.size.bit_length())
