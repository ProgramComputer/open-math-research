"""Exact arithmetic checks. Uses only the Python standard library."""
from math import comb, gcd
from itertools import product

N,A,B,G=12466934,11393069,16552671,1431820
L=A+B
W=((0,1,19794732),(1,1,1481899),(2,1,1681728),(239,87,3))

def slack(x,y,z,k):
    u,v,d=x-z,y-z,x-y
    p=u*(y+1)**k-v*y**k
    q=u*x**k-v*(x+1)**k
    r=d*(d*d-3*(u+v)+2) if k==2 else 0
    return L*y**(k+1)-N*x**(k+1)+A*p+B*q-G*r

def disc(poly):
    d,c,b,a=poly
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def homogeneous(poly,d,y):
    return sum(c*d**i*y**(len(poly)-1-i) for i,c in enumerate(poly))

f=[L-N,L-3*N,2*B-3*N,B-G-N]
g=[-2*(B-A),6*G-2*(B-A),3*G]
h=[A-B,A-2*G]

def verify_upper():
    assert A-2*G>0 and B-2*G>0 and G>0
    assert B>A>3*G and B>N and L>2*N and L-N==3*(B-A)
    assert gcd(N,L)==2
    # Verify identities on tensor grids. The total degree is at most three in every case.
    for x,y,z in product(range(4),repeat=3):
        assert slack(x,y,z,0)==(L-N)*x
        assert slack(x,y,z,1)==(B-N)*x*x+(A-B)*x*y+B*y*y+A*x-B*y+(B-A)*z
        d=x-y
        assert slack(x,y,z,2)==sum(homogeneous(p,d,y) for p in [f,g,h])+z*(2*(B-3*G)*x-2*(A-3*G)*y+B-A)
        e=y-x
        lower=((B-A)*x*(x-1)*(3*x+1)+e*(e-1)*((B+G)*e+B-2*G)
               +2*L*x*x*e+(A+3*B)*x*e*e-2*B*x*e)
        assert slack(x,y,z,2)==lower+z*(B-A)*(2*x+1)+2*(A-3*G)*e*(x-z)
    for p in [f,g,h]:
        shifted=[sum(comb(j,i)*p[j]*2**(j-i) for j in range(i,len(p))) for i in range(len(p))]
        assert min(shifted)>0
        print('shifted',shifted)
    M=120
    for i,j,k in [(1,0,0),(2*M,1,0),(M*M,M,1)]:
        p=[i*r+j*s+k*t for r,s,t in zip(f,g+[0],h+[0,0])]
        assert p[0]>0 and p[3]>0 and disc(p)<0
        print('positive cubic',p,'discriminant',disc(p))
    rows=[(slack(x,y,0,2),x,y) for y in range(1,M) for x in range(y,3*y)]
    assert len(rows)==14280 and min(rows)[0]==0
    assert [(x,y) for c,x,y in rows if c==0]==[(1,1),(2,1),(239,87)]
    print('finite range',len(rows),'least positive slack',min(r for r in rows if r[0]>0))

def verify_lower():
    n=326
    assert all(x+y<=n and w>0 and slack(x,y,0,2)==0 for x,y,w in W)
    CD=sum(w*x**3 for x,y,w in W)
    CO=sum(w*y**3 for x,y,w in W)
    assert (CD,CO)==(55891480,24933868) and CD*N==CO*L
    print('profile costs',CD,CO)
    # Reconstruct both costs directly from the resource sets for k opponents on D.
    # Conditional on the distinguished player's membership in the chosen set,
    # a and b are numbers of other members of the two sets.
    # A square of the load counts ordered pairs. Distinguish pairs with equal
    # indices and pairs involving the distinguished player.
    m=n-1
    for k in range(n):
        j=m-k
        def scaled(a,b):
            return (m*(m-1)+3*(a*k+b*j)*(m-1)
                    +a*(a-1)*k*(k-1)+b*(b-1)*j*(j-1)+2*a*b*k*j)
        costD=sum(w*x*scaled(x-1,y) for x,y,w in W if x)
        costO=sum(w*y*scaled(x,y-1) for x,y,w in W)
        assert costD==costO>0
    print('indifference for every opponent count 0 through 325')
if __name__=='__main__':
    verify_upper()
    verify_lower()
