"""Optional untrusted search for the centers used by verify.py."""
from decimal import Decimal as D, getcontext
from math import sin,pi
from verify import N,S,GRID,level,params,moment

getcontext().prec=90
data=params(D(level()[0])/S)

def initial(h):
    return D(sin(pi*h/(N+1.5)))

def solve(i,j):
    x=initial(i+.5)
    y=initial(0 if j==0 else j-.5+0.28/j)
    for _ in range(24):
        q,g,(a,b,c,d)=moment(x,y,data)
        det=a*d-b*c
        dx=(d*q-b*g)/det
        dy=(a*g-c*q)/det
        x-=dx
        y-=dy
        if max(abs(dx),abs(dy))<D('1e-72'):
            break
    else:
        raise ArithmeticError((i,j))
    return round(x*GRID),round(y*GRID)

for j in range(N//2+1):
    for i in range(N//2):
        print(*solve(i,j))
