"""Exact check of a three-step averaging obstruction. Requires Python 3.10+."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
import json

root = Path(__file__).resolve().parent
h = [Q(14,9), Q(24,11), Q(12,11)]
bound = Q(99,2110)
start = Q(1173,25000)
n = 5
indices = range(n)
zero = [Q(0)]*n


def sub(x,y):
    return [x[i]-y[i] for i in indices]


def ip(x,y):
    return sum(x[i]*y[i] for i in indices)


def rollout(x0,g):
    x = [x0]
    for i,t in enumerate(h):
        x.append(sub(x[-1],[t*b for b in g[i]]))
    return x+[zero]


def lower():
    r=json.loads((root/'coordinates.json').read_text())
    assert [Q(t,r['h_denominator']) for t in r['h']] == h
    def vector(a):
        assert len(a)==3
        return [Q(p,r['denominator']) for p in a]+[Q(0),Q(0)]
    g=[vector(v) for v in r['gradients']]+[zero]
    x=rollout(vector(r['x0']),g)
    v=[Q(p,r['denominator']) for p in r['f']]+[Q(0)]
    assert ip(x[0],x[0])==1
    slacks=[]
    for i,j in product(indices, repeat=2):
        if i==j:
            continue
        d=sub(g[i],g[j])
        slacks.append(v[i]-v[j]-ip(g[j],sub(x[i],x[j]))-ip(d,d)/2)
    assert len(slacks)==20 and min(slacks)>0
    for i in indices:
        print("Row", i, "scaled minimum", min(slacks[4*i:4*i+4])*198*10**14)
    benchmark=1/(2+4*sum(h))
    assert v[3]==start>bound==benchmark
    print('Benchmark', benchmark, 'cut', bound, 'witness', start)
    print('Ordered pairs', len(slacks), 'minimum slack', min(slacks))


def matrix(k,cert):
    # Matrix of bound * ||x0||^2 - (f3 - f*) + gamma * suffix
    # minus the asserted nonnegative combination of interpolation slacks.
    e=[[Q(i==j) for j in indices] for i in indices]
    g=e[1:]+[zero]
    x=rollout(e[0],g)
    m=[zero.copy() for i in indices]
    def add(t,v,w):
        for i,j in product(indices,repeat=2):
            m[i][j]+=t*(v[i]*w[j]+v[j]*w[i])/2
    add(bound,x[0],x[0])
    gamma=Q(cert['s'],cert['D'])
    assert gamma>0
    add(gamma,g[3],sub(x[k],x[3]))
    flow=sub(e[3],e[4])
    for i,j,p in cert['flow']:
        assert 0<=i<n and 0<=j<n and i!=j
        t=Q(p,cert['D'])
        assert t>0
        flow[i]+=t
        flow[j]-=t
        add(t,g[j],sub(x[i],x[j]))
        d=sub(g[i],g[j])
        add(t/2,d,d)
    assert flow==zero
    return m


def squares(m):
    m=[row.copy() for row in m]
    terms=[]
    for i in indices:
        a=m[i][i]
        assert a>0
        row=m[i].copy()
        terms.append((a,[v/a for v in row]))
        for j,l in product(indices,repeat=2):
            m[j][l]-=row[j]*row[l]/a
    assert m==[zero]*n
    return terms


def upper():
    certs=json.loads((root/'dual.json').read_text())
    assert len(certs)==3
    for k,cert in enumerate(certs):
        parts=squares(matrix(k,cert))
        print('Scaled pivot floors', [int(t*10**8) for t,_ in parts])
        print('Index',k,'positive pivots',len(parts),'multiplier',Q(cert['s'],cert['D']))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    lower()
    upper()
