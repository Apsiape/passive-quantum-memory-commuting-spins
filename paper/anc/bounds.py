"""Syntactic upper bound conditional only on the per-loop register bound.
Count both branches. Every loop condition gets its final visit too.
"""
import ast
from functools import lru_cache
from collections import Counter

def certify(reader):
    c=reader.compiler
    W=c.N
    @lru_cache(None)
    def bound(f):
        next_calls=Counter()
        deepest=0
        def visit(node,depth=0):
            nonlocal deepest
            depth+=isinstance(node,ast.While)
            deepest=max(deepest,depth)
            if isinstance(node,ast.Call):
                if node.func.id!='store': next_calls[node.func.id,depth]+=1
            if isinstance(node,ast.BinOp):
                helper={ast.Mult:'multiply',ast.FloorDiv:'quotient',ast.Mod:'remainder'}.get(type(node.op))
                if helper: next_calls[helper,depth]+=1
            for ch in ast.iter_child_nodes(node): visit(ch,depth)
        if f=='boot': next_calls['verify',0]=1
        elif f!='raw': visit(c.procs[f])
        observed=Counter(g for i,g,caller in c.links if caller==f)
        static=Counter()
        for (g,d),n in next_calls.items(): static[g]+=n
        assert static==observed,(f,static,observed)
        # Charge even the whole image for all local instructions.
        count=len(c.code)*(W+1)**deepest
        nesting=deepest
        for (g,d),n in next_calls.items():
            child,k=bound(g)
            count+=n*child*(W+1)**d
            nesting=max(nesting,d+k)
        return count,nesting
    limit,nest=bound('boot')
    assert bound.cache_info().currsize==len(c.addr)+1
    assert limit<reader.graph().last
    p=reader.r
    H=p.H
    for j in range(3):
        bits=p.CAT+30+9*j+H*(2-j)
        assert bits<=(3-j)*(H-13) and bits+43<=3*(H-17)
    assert (4*p.D+3)**3*16384<1<<40
    assert p.D>=16 and (1<<p.U)>2*p.ER+100
    return nest,limit.bit_length()

