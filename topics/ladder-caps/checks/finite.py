"""Exact marked-component transfer for the finite gap. Nonnegative digits encode coefficients."""
import sys, json
from pathlib import Path
from fractions import Fraction
from itertools import accumulate

def rows(N):
    cell = (3*N + (2*N+1).bit_length() + 15) // 8
    t = 1 << (8*cell)
    width = cell*(N+2)
    u = 1 << (8*width)
    U=8*width
    # We evolve before the marked interval, inside it, and after it.
    f=(1,0,0,1)
    m=(2,0,u,1)
    l=(0,0,0,0)
    def regular(v):
        a,b,c,d=v
        return (a+t*(b+t*c+d), 2*a+(1+t)*b+2*t*c+2*d,
                a+b+c,4*a+(2+2*t)*b+(1+t)**2*c+(4+t)*d)
    def exitval(v):
        a,b,c,d=v
        return a+t*(b+t*c+d)
    for n in range(1,N+1):
        free=exitval(f)
        marked=m[0]+t*m[1]+m[2]+exitval(l)
        dig=marked.to_bytes((marked.bit_length()+7)//8, 'little')
        tail=[0]*(3*n+1)
        for j in range(3*n-2,-1,-1):
            tail[j]=tail[j+1]+int.from_bytes(dig[j*width:(j+1)*width], 'little')
        def coefficients(s):
            assert 2*(s+1)>3*n-2
            packed=free-t*tail[s+1] if s+1<len(tail) else free
            digits=packed.to_bytes(width,'little')
            return [int.from_bytes(digits[i*cell:(i+1)*cell],'little') for i in range(n+1)]
        yield n,coefficients
        if n==N: break
        a,b,c,d=f
        e,g,h,i=m
        after=(e+t*g+h,e+g,0,2*e+(1+t)*g+h)
        l=tuple(x+y for x,y in zip(regular(l),after))
        m=(2*(a+t*b+t*t*c+t*d)+((e+t*g+2*h)<<U),
           2*a+(1+t)*b+2*t*c+2*d+((e+g)<<U),
           ((a+t*b+t*t*c+t*d)<<U)+((e+t*g+3*h)<<(2*U))+((h+i)<<(3*U)),
           a+t*b+t*t*c+t*d+((e+t*g+2*h)<<U)+(i<<(2*U)))
        f=regular(f)

def violation(p, a,b):
    # evaluate b^n P(x/b) and its first two derivatives at x=a
    val=der=sec=0
    scale=1
    for c in reversed(p):
        sec,der,val=sec*a+2*der,der*a+val,val*a+c*scale
        scale*=b
    return der*der-val*sec

def run(N,S0,S1,out):
    done={}
    for n,get in rows(N):
        for s in range(max(S0,(3*n-2)//2),min(S1,3*n-3)+1):
            if s in done:continue
            p=get(s)
            for a,b in [(-1,1),(-2,1),(-3,1),(-4,1),(-1,2),(-3,2),(-2,3),(-4,3),(-5,2),(-1,3),(-3,4),(-5,4),(-5,3),(-7,4)]:
                w=violation(p,a,b)
                if w<0:
                    done[s]=dict(cap=s,length=n,a=a,b=b,laguerre=str(w),coefficients=[str(v) for v in p])
                    break
        if n%20==0:print(n,len(done),flush=True)
    Path(out).write_text(json.dumps([done[s] for s in sorted(done)],separators=(',',':'))+'\n')
    print('missing',[s for s in range(S0,S1+1) if s not in done])
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4])
