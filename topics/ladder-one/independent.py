from fractions import Fraction as F
from functools import cache
from math import comb

def add(*rows):
    a = [0]*max(map(len, rows))
    for row in rows:
        for k, v in enumerate(row):
            a[k] += v
    while len(a)>1 and not a[-1]:
        a.pop()
    return a

def mul(a,b):
    return add(*([0]*k+[v*w for w in b] for k,v in enumerate(a)))

def literal(n):
    neighbors = [0]*(2*n)
    for col in range(n):
        edges = [(2*col,2*col+1)]
        if col:
            edges += [(2*col-2,2*col), (2*col-1,2*col+1)]
        for a,b in edges:
            neighbors[a] |= 1<<b
            neighbors[b] |= 1<<a
    @cache
    def row(mask):
        if not mask:
            return [1]
        v = mask & -mask
        mask ^= v
        edges = neighbors[v.bit_length()-1] & mask
        pieces = [row(mask)]
        while edges:
            u = edges & -edges
            edges ^= u
            pieces.append([0]+row(mask^u))
        return add(*pieces)
    return row((1<<(2*n))-1)

P=[literal(n) for n in range(22)]
for n in range(19):
    assert P[n+3]==add(mul([1,2],P[n+2]),mul([0,1],P[n+1]),mul([0,0,0,-1],P[n]))
Q=[list(reversed([(-1)**k*a for k,a in enumerate(p)])) for p in P]
D=[None]+[add(mul(Q[j],Q[j]),mul([-1],mul(Q[j-1],Q[j+1]))) for j in range(1,len(Q)-1)]
for j in range(1,len(D)-3):
    assert D[j+3]==add(mul([0,1],D[j+2]),mul([2,-1],D[j+1]),D[j])
for j,a in enumerate(map(F,['2/3','1/4','1/4','1/8','1/8','1/20','1/20','1/20']),1):
    d=D[j]
    assert len(d)==j+1
    b=[sum(v*comb(k,r)*a**(k-r)*(1-a)**r for k,v in enumerate(d) if k>=r) for r in range(j+1)]
    m=min(sum(b[r]*F(comb(k,r),comb(j,r)) for r in range(k+1)) for k in range(j+1))
    assert m>0
    print(j,a,m)
print('22 literal matching rows checked.')

# Literal edge-subset traversal with rejection at shared endpoints.
for n in range(9):
    edges = [(1 << (2*c)) | (1 << (2*c+1)) for c in range(n)]
    edges.extend((1 << (2*c+r)) | (1 << (2*c+r+2)) for c in range(n-1) for r in range(2))
    row = [0]*(n+1)
    def walk(i, used, k):
        if i == len(edges):
            row[k] += 1
            return
        walk(i+1,used,k)
        if not used & edges[i]:
            walk(i+1,used|edges[i],k+1)
    walk(0,0,0)
    assert row == P[n]
print('Literal edge-subset traversal checked through length 8.')
