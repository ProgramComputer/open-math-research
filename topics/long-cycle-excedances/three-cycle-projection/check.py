"""Exact scalar lower bound for the proposed three-cycle projection at one pair."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import cache
from math import isqrt

SCALE = 10**7

def upper(x):
    return Q(-(-x.numerator*SCALE // x.denominator), SCALE)


@cache
def budget(d, weighted):
    def kernel(p):
        return Q(160, 159+p*p)**d
    return upper(sum((p if weighted else 1)*kernel(p) for p in range(3,13,2))
                 + 13**3*kernel(13))


def certificate(n,k):
    if n < 251 or not (3*k-1 <= n < 4*k):
        raise ValueError("the old row must satisfy n≥251 and 3k−1≤n<4k")
    def tail(m, weighted=False):
        return budget(96*m//n, weighted)
    # S^{-1} <= sqrt(5n/6). Upper-round this only once.
    R=Q(isqrt((5*n*SCALE**2)//6)+1, SCALE)
    H=Q(0)
    error=triple=boundary=Q(0)
    for s in range(k,n+2-k):
        T=tail(s)
        if s==n+1-k:
            boundary+=2*((1+T)*(1+tail(k))-Q(1,4))/s
        else:
            V=tail(n-s, True)
            H+=Q(1,s)
            error+=Q(5,4*s)*(T*T+V*V+Q(2,5)*T*V)
        for i in range(k,s-k+1):
            j=s-i
            A,B=tail(i),tail(j)
            if s==n+1-k:
                boundary+=2*(1+A)*(1+B)*(1+tail(k))/(i*j)
                continue
            e=Q(1,2)+A+B+A*B
            loss=min((2*e+V)**2/8, Q(1,8)+(1+A)*(1+B)*(1+V)-1)
            triple+=2*loss/(i*j)
    if n+1==4*k:
        boundary+=Q(4,3*k**3)*(1+tail(k))**4
    return 1-tail(n,True)+Q(3,5)*(H-R/k)-error-triple-R*boundary


if __name__ == '__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int); parser.add_argument('k',type=int)
    args=parser.parse_args()
    margin=certificate(args.n,args.k)
    print(f'n={args.n} k={args.k} lower_bound_millionths={margin.numerator*10**6//margin.denominator}')
