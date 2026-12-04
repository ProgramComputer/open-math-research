from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import re
from flint import fmpz_poly as P

root = Path(__file__).resolve().parents[1] / 'lean'
orbit = (root / 'LadderOrbit.lean').read_text()
b = [P(list(map(int, re.search(rf'^def b{i} : Co := \[([^]]+)\]', orbit, re.M)[1].split(',')))) for i in range(15)]
x = P([0, 1])
c = [1-2*x, -6*x, -x*(1-7*x-x*x), x*x*(1-x), x**3*(x+1), -x**4]
comp = [[int(j == i+1) for j in range(6)] for i in range(5)] + [c[::-1]]
pairs = list(combinations(range(6), 2))
ext = [[comp[i][k]*comp[j][l]-comp[i][l]*comp[j][k] for k,l in pairs] for i,j in pairs]

def shift(v):
    return [sum((v[i]*ext[i][j] for i in range(15)), P()) for j in range(15)]

v0 = [P([1])] + [P() for _ in range(14)]
assert 2*b[0] == sum(shift([int(i == j) for j in range(15)])[k] * ext[k][i] for i in range(15) for k in range(15))
v1 = [u-b[0]*w for u,w in zip(shift(shift(v0)), v0)]
v = v1
for i in range(14):
    v = [u-b[i]*w for u,w in zip(shift(shift(v)), v1)]
assert v == [b[14]*w for w in v0]
assert all(p and min(p)>=0 for p in b)

def graph_row(n):
    edges = [{2*i, 2*i+1} for i in range(n)]
    edges += [{2*i+r, 2*(i+1)+r} for i in range(n-1) for r in range(2)]
    pieces = [1 << min(e) | 1 << max(e) for e in edges]
    pieces += [sum(1 << i for i in e|f) for e,f in combinations(edges,2) if e&f]
    @cache
    def count(left):
        if not left:
            return P([1])
        vertex = left & -left
        return count(left ^ vertex) + x*sum((count(left ^ p) for p in pieces if p & vertex and p & left == p), P())
    return count((1 << (2*n))-1)

rows = [graph_row(i)(-x) for i in range(6)]
for i in range(6, 41):
    rows.append(sum((c[j]*rows[i-j-1] for j in range(6)), P()))
for i in range(6, 11):
    assert rows[i] == graph_row(i)(-x)
D = [rows[i+1]**2-rows[i]*rows[i+2] for i in range(39)]
B = [2,2,12,12,25,25] + [100]*35

def check_positive(f, bound):
    if f.leading_coefficient() < 0:
        f = f + f.leading_coefficient()*(x**(f.degree()-1))*(bound-x)
    assert f and min(f) >= 0

for i in range(37):
    check_positive(D[i], B[i+1])
    if i >= 7:
        check_positive(D[i+2]-b[0]*D[i], 100)
for i in range(6):
    assert (-1)**i * rows[i](B[i]) > 0

u = [(-1)**i*rows[i](100) for i in range(18)]
d = [u[i+2]-133*u[i+1] for i in range(16)]
assert all(a > 0 for a in u[:8]+d[:6])
for i in range(10):
    assert d[i+6] == 66*d[i+5]+8178*d[i+4]+17774*d[i+3]+1373942*d[i+2]+81734286*d[i+1]+10770660038*u[i+2]
print('PASS: graph rows 0 through 10, exterior trace and full polynomial orbit, determinant and growth certificates, boundary seeds and recurrence index check.')
