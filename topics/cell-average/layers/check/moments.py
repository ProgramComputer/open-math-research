"""Numerical stress test from the original area and boundary averages.

Uses mpmath. This corroborates identities in the proof and is not a certificate.
"""
from math import comb
import mpmath as mp


def check(m):
    n, d = 2*m-1, m-1
    eps = mp.mpf('1e-60')

    def matrix(rows,cols,entry):
        return mp.matrix([[entry(i,j) for j in cols] for i in rows])

    def E(i):
        return mp.mpf(0 if i%2 else 2**i)

    def I(i):
        return E(i)/(i+1)

    def form(basis,func):
        return matrix(basis,basis,lambda a,b:func(a[0]+b[0],a[1]+b[1]))

    def monoms(p,q,h):
        return [(a,b) for a in range(p,h+1,2) for b in range(q,h+1-a,2)]

    def high(x):
        return max(abs(c) for c in x)

    # Get the square optimizer directly from monomial area and boundary matrices.
    indices = monoms(1,0,n)
    area = form(indices,lambda i,j:I(i)*I(j))
    sides = form(indices,lambda i,j:E(i)*I(j)+I(i)*E(j))
    lower_inv = mp.cholesky(area)**-1
    eig, U = mp.eigsy(lower_inv*sides*lower_inv.T)
    z = eig[len(eig)-1]
    q = lower_inv.T*U[:,len(eig)-1]
    q *= z**2/mp.fsum(c*(2**(i+j)) for c,(i,j) in zip(q,indices))
    assert 1 < z-(n+2)*(n+1)//2 < mp.mpf(31)/10
    assert high((sides-z*area)*q) < eps

    def L(a,b):
        return I(a)*I(b)-(E(a)*I(b)+I(a)*E(b))/z

    # Solve for every even moment of total degree 2n+2, without imposing
    # exchange. Use all multiples by monomials of degree n+2 in both ideals.
    A,b=mp.matrix(2*m+2,2*m+1),mp.matrix(2*m+2,1)
    for s in range(n+3):
        for coeff,(i,j) in zip(q,indices):
            if s%2==0:
                i,j=j,i
            if i+j==n:
                A[s,(i+s)//2] += coeff
            else:
                b[s] -= coeff*L(i+s,j+n+2-s)
    moments,err=mp.qr_solve(A,b)
    assert err<eps and high(A*moments-b)<eps
    assert max(abs(moments[j]-moments[2*m-j]) for j in range(m+1))<eps

    def T(a,b):
        return moments[a//2] if a+b==2*n+2 else L(a,b)

    def mu(i):
        return I(i)-E(i)/z

    cols = range(n+1)
    coeff=mp.lu_solve(matrix(cols,cols,lambda i,j:mu(i+j)),
                      mp.matrix([mu(n+1+i) for i in cols]))
    extra=mp.fsum(c*mu(n+1+i) for i,c in enumerate(coeff))

    def mu_aux(i):
        return extra if i==2*n+2 else mu(i)
    t = []
    for i in range(m+1):
        a,b=2*m+2*i,2*m-2*i
        t.append(T(a,b)-mu_aux(a)*mu_aux(b)+E(a)*E(b)/z**2)
    s = [t[i//2] if i%2==0 else t[d-i//2] for i in range(n+1)]
    assert all(s[i]>s[i+1] for i in range(d))

    # Closed-form coefficients enter only after construction of the moments.
    H=lambda i:z-(i+1)*(i+2)//2
    ell=lambda i:mp.mpf(comb(2*i,i))/(4**i)
    Q=lambda i:z/(ell(i)*H(i-2))
    D=lambda i:0 if i>n else H(i)/((2*i+1)*ell(i)**2*H(i-2))
    G=lambda i:Q(i)/D(i)
    F=lambda i:G(i)*G(n-i)/(G(0)*G(n))
    V=lambda i:Q(i+1)*Q(n-i+1)/(G(0)*G(n))
    assert all(abs(c-G(i)*G(j))<eps for c,(i,j) in zip(q,indices) if i+j==n)

    for p in [0,1]:
        r=m-p
        upper=[(p+2*j,n+1-p-2*j) for j in range(r+1)]
        lower=monoms(p,p,n-1)
        A=form(lower+upper,T)
        mid=len(lower)
        mu_schur=A[mid:,mid:]-A[mid:,:mid]*(A[:mid,:mid]**-1)*A[:mid,mid:]
        gamma=1/(z*z-mp.fsum(G(i)*Q(i)*G(j)*Q(j) for i,j in lower))
        J=matrix(range(r+1),range(r+1),lambda i,j:int(i+j==r))
        M=matrix(range(r+1),range(r+1),lambda i,j:t[abs(i-j)])
        a=mp.matrix([Q(i)*Q(j) for i,j in upper])
        form_rhs=mp.diag([D(i)*D(j) for i,j in upper])+M*J-gamma*a*a.T
        f=mp.matrix([F(2*i) if i<m else 0 for i in range(r+1)])
        v=mp.matrix([V(2*i) if i<m else V(0) for i in range(r+1)])
        assert high(M*f-v)<eps
        assert high(mu_schur-form_rhs)<eps
        assert high(mu_schur*f)<eps and high(mu_schur*J*f)<eps
        values=mp.eigsy(mu_schur,eigvals_only=True)
        assert abs(values[0])<eps and abs(values[1])<eps
        assert r==1 or values[2]>eps
        if p==1:
            mp.cholesky(M)
        else:
            S=matrix(range(r+1),range(r//2+1),lambda i,j:int(i==j or i+j==r))
            mp.cholesky(S.T*M*S)
    print('PASS',n,'delta',mp.nstr(H(n),12),'new rank',n-2)


if __name__=='__main__':
    mp.mp.dps=120
    for m in range(2,9):
        check(m)
