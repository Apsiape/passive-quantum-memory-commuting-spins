import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
if not __debug__: raise RuntimeError('run with assertions enabled')
from types import SimpleNamespace
import machine
import model
import energy
from test_letters import word,constant_terminal

def run():
    a=model.Reader(16,model.bench(n=32))
    r=a.r
    vm=a.emulator()
    killed=0
    def mutation(old,new,fn,args,answer):
        nonlocal killed
        assert model.SOURCE.count(old)==1,old
        compiler=machine.Compiler(a.c,16,a.params,model.SOURCE.replace(old,new)).build()
        other=model.Emulator(SimpleNamespace(compiler=compiler,image=model.Image(a.c,compiler)))
        x=vm.run(fn,*args)
        assert x==answer,(fn,x,answer)
        y=other.run(fn,*args)
        assert y!=answer,('surviving mutation',old,new)
        killed+=1
        print('rejected',fn,repr(new))
    q=(1967<<r.N)-1
    rec=(q<<(2*r.N))+(2<<(r.A+4))
    mutation('j==15))','j==14))','axial',(rec,2,15,(1<<r.T)-1),-1)
    mutation('(f!=0)&last','(f==1)&last','axial',(rec,2,0,0), (1<<(r.T+2))+1)
    tgt=(3<<(r.H+r.U-2))+(1<<(r.U-1))
    mutation('1+((types>>i)&1)','1','flags_for',(r.axis_const(tgt),7),42)
    mutation('return 2 if (s==1)&(rank==0) else 0','return 1 if (s==1)&(rank==0) else 0',
             'emit_label',(1,1,0),2)
    mutation('if rank<2:', 'if rank<1:','emit_label',(2,1,1),1)
    mutation('i<b-2+f','i<=b-2+f','fast_child',(1,22,23),0)
    mutation('a+c-i*z','a+c-i*z+1','fast_child',(r.label(1,1,2),3,100),0)
    mutation('>=(g>>2)', '>(g>>2)','terminal_bond',(1,24,10,2,4),1)
    atom=r.record(r.MID<<14,2,0)
    mutation('real==ticket','real!=ticket','switch',(0,0,atom),atom)
    mutation('(y==0)==pin','(y==0)!=pin','path_site',(512,0,0,1),r.path_site(512,0,0,1))
    earlier=r.record((r.MID<<14)+1,1+4*r.ref(r.MID,r.MID<<14),0)
    mutation('return css(ticket,2*D,2)','return css(ticket,2*D,1)','ticket_ok',(earlier,),1)
    mutation('if get(hi,i,G)!=0 else crop','if get(lo,i,G)!=0 else crop',
             'face',(0,constant_terminal(r),0,0),r.face(0,constant_terminal(r),0,0))
    w=word(r,(30,90,3*(q+1)//4),(8,0,15),(0,0,0),flight=lambda d:int(d[1]==0))
    mutation('if i==2 else -2','if i==2 else 1','chart_ok',
             (r.low(w>>1,r.START),w>>(1+r.START)),0)
    mutation('if not outer(a,d,1):','if False:','raw_bond',(0,1<<r.A,0),0)
    # The U mutation has a forbidden irrational charge for label g.
    env={}
    src=Path(energy.__file__).read_text(encoding='utf8')
    exec(src.replace('(int(slow!=0),0)','(int(slow==1),int(slow==2))'),env)
    t=1<<r.T
    # First command position is a centre of this window.
    q=1967<<r.N
    data=word(r,(q-1,)*3,(15,)*3,(t-1,)*3)
    # Use the incoming raw corner's visible command, low neighbours blank.
    from test_letters import assemble,raw_record
    from itertools import product
    record={}
    for d in product((0,1),repeat=3):
        coords=tuple(0 if i else q-1 for i in d)
        record[r.delta(*d)]=raw_record(r,coords,cmd=int(all(d)))
    data=assemble(r,(data>>1)&((1<<r.START)-1),record)
    assert r.valid(data) and energy.site(r,data,'U')['K']==(1,0)
    assert env['site'](r,data,'U')['K']==(0,1)
    print('rejected U cost sqrt(2) for nonzero g')
    print('Mutations:',killed,'recompiled readers and one energy function killed')
if __name__=='__main__': run()

