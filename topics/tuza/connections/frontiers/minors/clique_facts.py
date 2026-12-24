"""Check the finite clique and subgraph facts in the adjacency argument."""
from itertools import combinations
from obstruction import subsets

def check(n):
    E = list(combinations(range(n), 2))
    triangles = [sum(1<<E.index(e) for e in combinations(v,2))
                 for v in combinations(range(n),3)]
    full = (1<<len(E))-1
    expected = {4:1,5:2}[n]

    def pack(x):
        return max([0]+[1+pack(x^t) for t in triangles if x&t==t])

    def cover(x):
        return all(x&t for t in triangles)

    def standard(x):
        todo = [t for t in triangles if t&x==t]
        while todo:
            component = todo.pop()
            while True:
                found = next((t for t in todo if t&component),0)
                if not found:
                    break
                component |= found
                todo.remove(found)
            labels = set().union(*(e for j,e in enumerate(E) if component>>j&1))
            if len(labels) not in (4,5) or component.bit_count()!=len(labels)*(len(labels)-1)//2:
                return False
        return True

    assert pack(full)==expected
    tau = min(x.bit_count() for x in subsets(full) if cover(x))
    assert tau==2*expected
    for j in range(len(E)):
        e = 1<<j
        assert any(x&e and x.bit_count()==tau and cover(x) for x in subsets(full))
        assert pack(full^e)==expected
        assert not standard(full^e)
    for x in subsets(full):
        if x!=full and standard(x):
            assert pack(x)<expected
    print(f'K{n}: {1<<len(E)} restrictions, rank {expected}, cover cost {tau}')
if __name__=='__main__':
    check(4)
    check(5)
    print('PASS')
