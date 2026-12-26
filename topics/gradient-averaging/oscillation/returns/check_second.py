"""Rational checks for second-contact.md. Python 3.10+, standard library."""
from fractions import Fraction as F
from itertools import product
from random import Random


rng = Random(69388)


def sample():
    return F(rng.randint(-10, 10), rng.randint(1, 8))


def verify_rows(r, s):
    """The two runs occupy 0..r and r+1..s. Permit early exits to repeated labels."""
    N = s+4
    source = [rng.randint(2, 12) if i<=r or i>s else 0 for i in range(N+1)]
    psi = [F(i,sum(source)) for i in source]
    lam = [[F(0) for _ in source] for _ in source]
    for i in range(s+1,N):
        lam[i][N] += psi[i]
    for i in range(r+1):
        z = psi[i]/4
        lam[i][s+1] += z
        lam[s+1][N] += z
        if i != r:
            lam[i][r] += 3*z
        lam[r][s+3] += z
        lam[s+3][N] += z
        for j in range(r+1,s+1):
            v = z/(s-r)
            lam[r][j] += 2*v
            lam[j][s+2] += v
            lam[s+2][N] += v
            if j != s:
                lam[j][s] += v
            lam[s][N] += v
    for i in range(N+1):
        assert psi[i]+sum(row[i] for row in lam) == sum(lam[i])+int(i==N)
    h = [F(rng.randint(4,8),4) for _ in range(N)]
    P = 3+abs(sample())
    A,D = sample(),sample()
    g = [A]*(r+1)+[D]*(s-r)+[A,D,sample(),sample()]
    base = P*sum(z*v for z,v in zip(psi,g))
    def direct(a,b,shift=False):
        labels = [v+a*int(i<=r)+b*int(r<i<=s) for i,v in enumerate(g)]
        start = P*sum(z*v for z,v in zip(psi,labels)) if shift else base
        x = [start]
        for step,grad in zip(h,labels):
            x.append(x[-1]-step*grad)
        y = [u-v for u,v in zip(x,labels)]
        val = start**2/(2*P)-labels[-1]**2/2
        for i,row in enumerate(lam):
            val -= psi[i]*labels[i]*y[i]
            val += sum(z*labels[j]*(y[i]-y[j]) for j,z in enumerate(row) if z)
        return val
    def run(j,l):
        pairs = [(i,k,lam[i][k]) for i in range(j,l+1) for k in range(l+1,N+1)]
        mass = sum(z for i,k,z in pairs)
        bar = sum(z*(1+sum(h[j:i])) for i,k,z in pairs)/mass
        E = sum(z*g[k] for i,k,z in pairs)/mass
        return sum(h[j:l+1]), h[l]-1, bar, E, P*mass
    H,t,B,E,p = run(0,r)
    H1,t1,B1,E1,p1 = run(r+1,s)
    Y,X = base-(H-t)*A,base-H*A
    W = base-p*(A-E)
    assert W == P*(g[N]-sum(lam[i][j]*(g[j]-g[i]) for i in range(r+1,N) for j in range(N+1)))
    assert P*(direct(1,0)-direct(-1,0))/2 == -p*(base-B*A)+H*base+t*p*(E-A)
    assert P*(direct(0,1)-direct(0,-1))/2 == -p1*(X-B1*D-Y)+H1*W+t1*p1*(E1-D)
    def second(a,b):
        return P*(direct(a,b,True)+direct(-a,-b,True)-2*direct(0,0,True))
    assert second(1,0)==p*(2*B-p)
    assert second(0,1)==2*B1*p1
    assert (second(1,1)-second(1,0)-second(0,1))/2==t*p1


def mass_bounds():
    counts = [0]*5
    for R,R1,t in product([F(1),F(2),F(9,4),F(3)], [F(1),F(2),F(3)],
                           [F(i,8) for i in range(1,9)]):
        H = R+t
        for z in {F(0),F(1,2),F(2,3),F(3,4),F(1)}:
            bar = 1+(R-1)*z
            B = R-bar
            if 2*bar<=H:
                continue
            bound = 1 if R==1 else z
            for scale in [F(1,5),F(1,2),F(4,5)]:
                p = H+scale*(2*bar-H)
                c = (H*R/p-B-t)/t
                assert c>0
                p1 = min(p*bound, 2*R1*p*(2*bar-p)/t**2)
                if p1==0:
                    continue
                assert p1*t**2<=R1*(R**2-p*B)
                i = (0 if bar>=2 else 1) if R>=2 else (2 if R1>=2 else (3 if t*t<=F(1,2) else 4))
                counts[i]+=1
                if c>=1:
                    continue
                assert R<4
                for t1,L in product([F(1,3),F(1)], [F(1,2),F(2),F(7)]):
                    eta = (R1+t1)/p1
                    assert (eta*(L+R)+t)**2 > t1**2*L/R1
                    assert eta*(R**2-p*B)/t-t >= t1*t/R1
    assert all(counts)
    return counts


def geometry():
    counts=[0,0]
    for t, R1, b, f, c, d, de, z in product([F(2,3),F(1)], [F(1),F(2)], [F(4),F(6)],
            [F(i,2) for i in range(-4,10)],[F(1),F(2)],[F(5,4),F(3,2)],
            [F(4,3),F(3,2)], [F(0),F(1,2)]):
        if (b+f)*(t*b-R1*f)<(d-1)*(t+R1*d)+R1*z*z:
            continue
        if (f-c)*(t*b-R1*f)<(d-de)*(t+R1*d)+R1*z*z:
            continue
        if d*d+f*f+z*z<de*de+c*c:
            continue
        assert c<=f<t*b/R1
        counts[int(d<de)]+=1
    assert all(counts)
    return counts


if __name__=="__main__":
    assert __debug__
    trials=0
    for s in range(1,8):
        for r in range(s):
            for _ in range(4):
                verify_rows(r,s)
                trials+=1
    print("Two derivatives and three Hessian entries",trials)
    print("Exit-mass inequalities by case",mass_bounds())
    print("Transverse bounds by normal ordering",geometry())
