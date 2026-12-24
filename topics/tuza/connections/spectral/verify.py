"""Exact rational bounds and finite tests. Python 3.9+, no third-party imports."""
from fractions import Fraction as Q
from math import isqrt
from itertools import combinations
from collections import defaultdict
from sys import flags

def atan_bounds(x):
    partial = sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(10))
    return partial, partial + x**21/21

def sqrt_interval(q):
    scale = 10**10
    k = isqrt(q.numerator * scale**2 // q.denominator)
    return Q(k, scale), Q(k+1, scale)

def bounds():
    al, ah = atan_bounds(Q(1, 5))
    bl, bh = atan_bounds(Q(1, 239))
    lo, hi = 16*al-4*bh, 16*ah-4*bl
    assert Q(314159,100000) < lo < hi < Q(22, 7)
    p4 = Q(1,2)-16*atan_bounds(Q(1,17))[1]/lo
    assert p4 > Q(20075,100000)
    assert 3/(8*p4) < Q(1869,1000)
    scale = 10000
    gain = Q(19,500)/((1+Q(1700,2500))*hi)
    p5 = Q(0)
    factor = 8*sqrt_interval(Q(2))[1]/(3*Q(314159,100000))
    for i in range(6300, scale):
        r = Q(i,scale)
        x = min(1, r/sqrt_interval(1-r*r)[1])
        h = 1-x
        tail = factor * h * sqrt_interval(h)[1]*(1-Q(3,20)*h)
        weight = lambda q: (3*q-q**3)/2
        p5 += (weight(r+Q(1,scale))-weight(r))*max(0,1-12*tail)
    assert p5 > Q(14794348,100000000)
    assert gain > Q(7,1000)
    assert 2*Q(1479,10000)*Q(5,3) == Q(1,2)-Q(7,1000)
    print("p4 > %.9f, p5 > %.9f, cut gain > %.9f (truncated display)" %
          tuple((x*10**9//1)/10**9 for x in (p4,p5,gain)))

# Cabello, Estebaranz and Garcia-Alcaine, equations (1)-(9).
base_rows = (
    ("0001","0010","1100","1-00"),
    ("0001","0100","1010","10-0"),
    ("1-1-","1--1","1100","0011"),
    ("1-1-","1111","10-0","010-"),
    ("0010","0100","1001","100-"),
    ("1--1","1111","100-","01-0"),
    ("11-1","111-","1-00","0011"),
    ("11-1","-111","1010","010-"),
    ("111-","-111","1001","01-0"))
def dot(u,v):
    return sum(x*y for x,y in zip(u,v))
def check_frame(vectors):
    assert all(dot(v,v) for v in vectors)
    assert all(dot(v,w)==0 for v,w in combinations(vectors,2))

def rays():
    ends = defaultdict(list)
    for i,row in enumerate(base_rows):
        for word in row:
            v = tuple(-1 if c=='-' else int(c) for c in word)
            ends[v].append(i)
    assert len(ends)==18 and all(len(row)==2 for row in ends.values())
    edges = {tuple(pair):v for v,pair in ends.items()}
    assert len(edges)==18
    for i in range(9):
        check_frame([v for edge,v in edges.items() if i in edge])
    return edges

def rotation(v):
    a,b,c,d=v
    return (v,(-b,a,-d,c),(-c,d,a,-b),(-d,-c,b,a))

def check_lift(q):
    assert q>=3 and q%2
    n = 9*q
    links={}
    for (i,j),v in rays().items():
        for k in range(q):
            links[i*q+k,j*q+(k+1)%q]=v
    cone = {(u,n+i) for u in range(n) for i in range(4)}
    edges = set(links)|cone
    assert len(edges)==6*n
    books=defaultdict(list)
    for u,v,w in combinations(range(n+4),3):
        triangle = ((u,v),(v,w),(u,w))
        if all(e in edges for e in triangle):
            assert v<n<=w
            ray = rotation(links[u,v])[w-n]
            for e in triangle:
                books[e].append(ray)
    assert set(books)==edges
    for book in books.values():
        assert len(book)==4
        check_frame(book)
    assert n%2==1 and len(links)==2*n
    # For b copies joined at one spoke, 4p(8n-4)b > 6nb bounds the union.
    assert 4*Q(20075,100000)*(8*n-4) > 6*n
    print(f"q={q}: vertices={n+4}, edges={len(edges)}, triangles={8*n} all frames verified")

def obstruct_k6():
    # In K6 an orthogonal representation restricts to the edges of K5.
    # Fix the four vectors incident with vertex 4 as coordinate axes.
    # Remaining vectors each use one or two available coordinates.
    choices = []
    for i,j in combinations(range(4),2):
        choices.append([s for s in range(1,16) if not (s & ((1<<i)|(1<<j)))])
    from itertools import product
    pairs = list(combinations(range(4),2))
    for supports in product(*choices):
        assert any(supports[a]&supports[b] and set(pairs[a])&set(pairs[b])
                   for a,b in combinations(range(6),2))
    print("K6: no compatible supports among 729 possibilities")

if __name__=='__main__':
    if flags.optimize:
        raise SystemExit("Run without -O")
    bounds()
    for q in (3,5,7,9,11):
        check_lift(q)
    obstruct_k6()
