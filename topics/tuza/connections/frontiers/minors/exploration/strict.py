"""Relaxed separator profiles, using integer inequalities. Optional Z3 5.5."""
import sys
if len(sys.argv)>1 and sys.argv[1].endswith('/'):
    sys.path.insert(0, sys.argv.pop(1))
from z3 import Solver, Int, Or, And, sat, unsat, If, Implies
from itertools import combinations
n=4
edges=list(combinations(range(n),2))
def powerset(x):
    y=x
    while y:
        yield y
        y=(y-1)&x
    yield 0
def pretty(x):
    return ''.join(chr(97+i) for i in range(6) if x>>i&1) or '-'
def solve(K=63, delta=1, extra=None, symmetry=False, show=False, strict={0}):
    s=Solver()
    ls=sorted(powerset(K),key=lambda x:(x.bit_count(),x))
    tris=[x for x in ls if x.bit_count()==3 and len(set().union(*(edges[i] for i in range(6) if (x>>i)&1)))==3]
    def tr(x):
        return [0]+[t for t in tris if x&t==t]
    def tf(x):
        return [i for i in powerset(x) if len(tr(i))==1]
    free=tf(K)
    def var(tag):
        return [{i:Int(tag+str(k)+pretty(i)) for i in ls} for k in range(2)]
    p,c=var("p"),var("c")
    for k in range(2):
        s.add(p[k][0]==0,c[k][0]<=0)
        for i in ls:
            for j in powerset(i):
                if (i^j).bit_count()!=1: continue
                for a in (p[k],c[k]):
                    s.add(a[i]-a[j]>=0,a[i]-a[j]<=1)
            for t in tr(i)[1:]:
                s.add(p[k][i]>=1+p[k][i^t])
            s.add(Or(*[(i^j).bit_count()+c[k][j]<=2*p[k][i]-int(k in strict) for j in tf(i)]))
    for x in ls:
        q=Int('q'+pretty(x))
        vals=[p[0][i]+p[1][x^i] for i in powerset(x)]
        for v in vals:
            s.add(q>=v)
        s.add(Or(*[q==v for v in vals]))
        if x==K:
            s.add(q==delta)
            for j in free:
                s.add((K^j).bit_count()+c[0][j]+c[1][j]>=2*delta+1)
        else:
            s.add(Or(*[(x^j).bit_count()+c[0][j]+c[1][j]<=2*q for j in tf(x)]))
    if symmetry:
        s.add(p[0][K]>=p[1][K])
    if extra is not None:
        extra(s,p,c,ls,free)
    ans=s.check()
    print('S',pretty(K),'drop',delta,ans,flush=True)
    if ans==sat and show:
        m=s.model()
        for i in ls:
            print(pretty(i).ljust(7), *[('%2s'%str(m[a[i]])) for a in p+c],m[Int('q'+pretty(i))], 'triangle' if i not in free else '')
    return ans
if __name__=='__main__':
    print('edges',edges)
    for k in [7,13,15,45,31,63]:
        for i in range(1,(k.bit_count()-1)//2+1):
            solve(k,i,show=True)
