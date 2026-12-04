"""Independent truncated exponential convolution and endpoint checks."""
from fractions import Fraction as Q
from functools import cache
from math import isqrt,factorial,floor,ceil
from pathlib import Path
import json

SCALE = 1 << 44
P = 33
V = tuple(range(2-P,P,2))
LOG_UPPER = Q(11,4)


def up(x):
    return ceil(Q(x)*SCALE)


def mul(x,y,cap):
    z = [0]*(cap+1)
    for a,ca in enumerate(x):
        if ca:
            for b,cb in enumerate(y[:cap+1-a]):
                if cb:
                    z[a+b] += ca*cb
    return list(map(lambda m: -(-m//SCALE),z))


def series_exp(terms, cap):
    monom = [SCALE] + [0]*cap
    output = monom[:]
    for j in range(1,cap//4+1):
        monom = mul(monom,terms,cap)
        denominator = factorial(j)
        for b in range(4*j,cap+1):
            output[b] += -(-monom[b]//denominator)
    return [Q(m,SCALE) for m in output]


def bound(lo, hi, k, limit=0, inlet=0, physical_angle=None):
    lo,hi,inlet = map(Q, (lo,hi,inlet))
    e = min(16,(k-1)//2)
    assert e>=3 and k>=13
    load=max(Q(6,5),lo*inlet**2/limit) if limit else Q(6,5)
    t=load*k/hi
    A=max(inlet,Q(isqrt(floor(SCALE**2*t)),SCALE))
    if physical_angle is not None:
        A=Q(physical_angle)
    assert 0<A and (A<=inlet or A*A<=t)
    least=1-Q(1,k)
    assert (P*P+1)*load*least>=2*e*hi
    @cache
    def kern(p,g):
        return Q(up((1+Q(p*p-1,2*e)*load*g/hi)**-e),SCALE)
    tail=2*P**3*kern(P,least)
    universal=(sum(kern(p,least) for p in V)+tail)/2
    uniform=(1-LOG_UPPER*universal/(16*A))**-16

    def atoms(j):
        return max(hi/load*j*(j/A)**(h-1)/factorial(h) for h in range(floor(lo),floor(hi)+1))

    def regular(g):
        return Q(1,2*factorial(floor(g))) if g>=2 else 1/g

    values=[Q(0),tail*uniform,tail*uniform/A,tail*universal*uniform/A**2,tail*atoms(universal)]
    cap=floor(5*(hi-1+Q(1,k)))
    probability=Q(4,7) if k>=100 else Q(59,100) if k>=22 else Q(61,100)
    for a in (p for p in V if p>0):
        @cache
        def gap(g):
            return sum(kern(p,g)/abs(p-a) for p in V if p!=a)+tail/2
        terms=[0]*4
        for b in range(4,cap+1):
            g=max(Q(1),Q(b-1,4))
            if b<=4:
                mass=Q(1)
            elif b<=8:
                mass=1/(g-Q(1,k))-Q(4,b)
                if b==8:
                    mass+=Q(1,4*k)
            else:
                mass=(Q(1,4)+Q(1,k))*regular(g)
            terms.append(up(mass*gap(g-Q(1,k))/A))
        for b,c in enumerate(series_exp(terms,cap)):
            g=max(Q(1),lo-Q(b,4))
            prob=max(probability,1/g)
            rho=kern(a,g if b else hi)
            twice=2*c
            if a==1 and b:
                values[0]+=twice*prob
            if a>1:
                values[1]+=twice*a*rho*prob
            values[2]+=twice*rho*regular(g)/A
            if b<=5*(hi-2+Q(1,k)):
                g=max(Q(1),lo-1-Q(b,4))
                values[3]+=twice*kern(a,1)*gap(g-Q(1,k))*regular(g)/A**2
        values[4]+=2*kern(a,1)*atoms(gap(least))
    baseline=1 if lo<3 else Q(547,500)
    return baseline-sum(values)


def check_endpoint_and_bins():
    # Independent traversal of the original root-cycle recurrence.
    for k in [8,13,22,31,83,84,97,100,250]:
        old=3*k-1
        d=[Q(1)]
        for n in range(1,old+2):
            d.append(sum(d[:n-k+1],Q(0))/n if n>=k else Q(0))
        assert d[old]==(1+sum(Q(1,r) for r in range(k,2*k)))/old
        assert 2*k*d[old]>1
        assert (old+1-k)//k == 2
        bins={}
        for s in range(k,old+2):
            b=ceil(Q(4*s,k))
            assert (b-1)*k<4*s<=b*k and b*k<=5*s
            bins[b]=bins.get(b,Q(0))+k*abs(d[s]-d[s-1])
        for b,m in bins.items():
            g=max(Q(1),Q(b-1,4))
            expected=(Q(1) if b==4 else 1/(g-Q(1,k))-Q(4,b)+(Q(1,4*k) if b==8 else 0)) \
                if b<=8 else (Q(1,4)+Q(1,k))/(2*factorial(floor(g)))
            assert m<=expected


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ledger", type=Path, nargs="?", default=Path(__file__).with_name("occupancy-results.json"))
    args = parser.parse_args()
    check_endpoint_and_bins()
    ledger = json.loads(args.ledger.read_text())
    outcomes = {}
    for row in ledger["slabs"]:
        lo, hi = Q(row["lower_aspect"]), Q(row["upper_aspect"])
        limit = row["max_cutoff"] or 0
        angle = row["k_sin_floor"] if row["region"] == "physical_angle" else None
        answer = bound(lo, hi, row["min_cutoff"], limit, row["min_k_sin"], angle)
        assert floor(10**6*answer) >= row["margin_floor_millionths"]
        outcomes.setdefault(row["region"], []).append(floor(10**6*answer))
    for name, values in outcomes.items():
        print(name, len(values), "minimum independent margin in millionths", min(values))
