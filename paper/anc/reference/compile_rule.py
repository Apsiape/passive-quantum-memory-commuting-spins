"""Compile the compensation interface. No target-size parameter is sampled.
Use python -I -B compile_rule.py. See the paper for register conventions.
"""
from itertools import product
from pathlib import Path
import json

def build():
    bits = (0,1)
    tab = dict(format=1, sub=16, report=2,
               frame=dict(box=1967, pitch=281, gap=41, start=140, lanes=7,
                          tracks=[24,56,88,104,152,184,216]),
               depth=64)
    tab['flags'] = [[hit,short,hit*(1+short)] for hit,short in product(bits,repeat=2)]
    # Per axial raw position (0 ordinary, 1 first, 2 last).
    # For offset zero only, emit A if 'a'. The command tap also needs
    # first in the other two axes. 'cut' means subtract one from t.
    rows = []
    for flag,raw,j in product(range(3),range(3),range(16)):
        a = int(flag!=0 and raw==2 and j==0)
        cut = int(flag==2 and raw==2 and j==15)
        cmd = int(raw==1 and j==0)
        rows.append([flag,raw,j,cut,a,cmd])
    tab['subcell'] = rows
    # A physical query moves to the adjacent repeat or stays. Apply a
    # report displacement there. Each output is a raw tap and subindex.
    tab['taps'] = [[j,m,k,*divmod(j+m+k,16)]
                   for j,m,k in product(range(16),range(-1,2),range(-2,3))]
    # affine offset update o' = o + displacement + c_current * len_current
    # + c_left * len_left. The predicates are ordered interval classes.
    tab['walk'] = [[-1,0,1],[0,0,0],[1,-1,0]]
    tab['reset'] = [[end,reset, int(end==reset), int(reset)]
                    for end,reset in product(bits,repeat=2)]
    # Input parent: slow 0,1,g. fast 0,A,B,tree. Terminal with fast
    # has a tree root. Type/potential tests are performed before routing.
    tab['routes'] = []
    for both,terminal,slow,fast,at in product(bits,bits,range(3),range(4),bits):
        legal = (both or fast==0) and (
            (slow==1 and fast in (0,3)) if terminal else (not slow or not fast))
        output = [slow,fast] if at else [0,0]
        tab['routes'].append([both,terminal,slow,fast,at,*(output if legal else [-1,-1])])
    tab['slow'] = [[0,0],[2,0],[1,1]]
    tab['fast'] = [[0,0,0],[1,1,-2],[1,1,-1]]  # A count, b coeff and constant for B
    # Tree dyadic-style ordered prefix clipping at each of A, A+B.
    # clip endpoints to [start,stop]. selector 0 start, 1 endpoint, 2 stop
    tab['clip'] = [0,1,2]
    tab['leaf'] = [[a,tot,1 if a else (2 if tot else 0)]
                   for a,tot in product(bits,repeat=2) if a<=tot]
    # The only output on the accessible command repeat. rank=x+t*(y+t*z).
    tab['lanes'] = ['slow0','slow1','fast_from_2']
    # Relative observer position in each coordinate. For fixed axes the
    # full signed offset and residue travel as data. Free axes see no flag.
    # delta: owner index minus observer index.
    tab['context'] = [[near,delta,('offset' if near else 'far')]
                      for near,delta in product(bits,range(-1,2)) if not near or delta==0]
    # Chamber state: used, presence of observer in range. Emit fragment id
    # 0 = minus, 1 = plus. Remaining columns are formal real coefficients
    # (+,-) at observer and formal net transfer from owner to observer.
    tab['switch'] = [[used,seen,1-used,
                      used*seen,-used*seen,used*seen,-used*seen]
                     for used,seen in product(bits,repeat=2)]
    tab['path'] = [[0,1-bit] for bit in bits]  # pin indices left,right
    # Cases on deleting a minimal visible atom. If there are other
    # visible atoms, the minus value is their full window, else blank.
    tab['erase'] = [['rest','full',-1,1],['empty','full',-1,1]]
    return tab

if __name__=='__main__':
    Path(__file__).with_name('rule.json').write_text(
        json.dumps(build(),sort_keys=True,separators=(',',':'))+'\n',encoding='utf8',newline='\n')

