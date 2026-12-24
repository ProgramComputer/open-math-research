"""Try to violate the separator disjunction. Run with Python >=3.10 and z3-solver."""
from itertools import permutations
from z3 import And, Or, Solver, Int, unsat
from obstruction import V, edges, S, subsets, triangles

def relabel(x, permutation):
    result = 0
    for j,(u,v) in enumerate(edges):
        if (x>>j)&1:
            pair = tuple(sorted((permutation[u],permutation[v])))
            result |= 1<<edges.index(pair)
    return result

def run(boundary, drop):
    masks = list(subsets(boundary))
    faces = [t for t in triangles if t&boundary==t]
    q = [{x:Int(f'q{i}_{x}') for x in masks} for i in range(2)]
    c = [{x:Int(f'c{i}_{x}') for x in masks} for i in range(2)]
    check = Solver()
    # q = packing gain. c = absolute cost minus twice the original packing.
    tight = [{x:c[i][x]==2*q[i][x] for x in masks} for i in range(2)]
    for i in range(2):
        check.add(q[i][0]==0)
        for x in masks:
            check.add(c[i][x]<=2*q[i][x])
            for j in range(6):
                if not (x>>j)&1:
                    continue
                y = x^(1<<j)
                for value in (q[i],c[i]):
                    check.add(value[x]>=value[y],value[x]<=value[y]+1)
            for t in faces:
                if t&x==t:
                    check.add(q[i][x]>=1+q[i][x^t])
                    check.add(Or(*[c[i][x]==1+c[i][x^(1<<j)] for j in range(6) if (t>>j)&1]))
    for x in masks:
        check.add(q[0][x]+q[1][x^boundary]<=drop)
        check.add(c[0][x]+c[1][x]+(boundary^x).bit_count()>=2*drop+1)
        if x.bit_count()<=3:
            check.add(Or(*[~tight[i][x] for i in range(2)]))
    if boundary==S:
        for i in range(2):
            exceptional = And(*[And(tight[i][t],Or(*[
                tight[1-i][t^(1<<j)] for j in range(6) if (t>>j)&1])) for t in faces])
            check.add(~exceptional)
    result = check.check()
    print(f'edges {boundary:06b} drop {drop}: {result}',flush=True)
    assert result==unsat

def main():
    cases = 0
    for x in sorted(subsets(S)):
        if x.bit_count()<3 or x!=min(relabel(x,p) for p in permutations(V)):
            continue
        for drop in range(1,(x.bit_count()-1)//2+1):
            run(x,drop)
            cases += 1
    assert cases==9
    print('PASS')
if __name__=='__main__':
    main()
