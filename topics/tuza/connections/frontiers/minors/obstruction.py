"""Two numerical K4 separator examples. Python 3.10+, no external packages."""
from itertools import combinations

V = range(4)
edges = list(combinations(V, 2))
S = (1 << 6) - 1

def subsets(x):
    y = x
    while y:
        yield y
        y = (y - 1) & x
    yield 0

def mask(test):
    return sum(1 << i for i, uv in enumerate(edges) if test(uv))

stars = [mask(lambda uv: x in uv) for x in V]
triangles = [S ^ x for x in stars]
matchings = [m for m in subsets(S) if m.bit_count()==2 and
             all((s&m).bit_count()==1 for s in stars)]
cycles = [S ^ m for m in matchings]
assert len(matchings)==3

def contains(x, family):
    return any(y&x==y for y in family)

def one(x, side):
    # p_i(I) - p_i(empty), t_i(I) - 2p_i(empty)
    p = int(contains(x, triangles+cycles))
    assigned = cycles[:1] if side == 0 else cycles[1:]
    if not contains(x, triangles):
        return p, int(x in assigned)
    t = min((x ^ y).bit_count() + int(y in assigned) for y in subsets(x)
            if not contains(y, triangles))
    return p, t

def two(x, side):
    if side==0:
        p = int(bool(x)) + int(contains(x,matchings))
        t = x.bit_count()-1-int(contains(x,stars))
    else:
        p = int(contains(x,stars+triangles))
        p += int(x==S)
        t = p
    return p,t

def check(delta, profile):
    sides = [{x: profile(x, i) for x in subsets(S)} for i in range(2)]
    joint = {}
    for x in subsets(S):
        p = max(sides[0][y][0]+sides[1][x^y][0] for y in subsets(x))
        t = min((x^y).bit_count()+sides[0][y][1]+sides[1][y][1] for y in subsets(x))
        joint[x] = p,t
    for table in sides+[joint]:
        assert table[0][0]==0
        for x in subsets(S):
            p,t = table[x]
            for e in [1<<i for i in range(6) if (x>>i)&1]:
                a,b = table[x^e]
                assert 0<=p-a<=1 and 0<=t-b<=1
            for tri in triangles:
                if tri & x != tri:
                    continue
                assert p>=1+table[x^tri][0]
                assert t==1+min(table[x^(1<<i)][1] for i in range(6) if tri>>i&1)
            if table is joint and x==S:
                assert (p,t)==(delta,2*delta+1)
            else:
                assert t<=2*p,(x,p,t)
    tight = [{x for x,(p,t) in table.items() if t==2*p} for table in sides]
    if delta==2:
        assert all(x in triangles for x in tight[0] if x.bit_count()<=3)
        assert not any(x.bit_count()<=3 for x in tight[0]&tight[1])
    print(f'drop {delta}: both sides and join checked on 64 subsets, normalized join {joint[S]}')
if __name__=='__main__':
    check(1, one)
    check(2, two)
    print('PASS')
