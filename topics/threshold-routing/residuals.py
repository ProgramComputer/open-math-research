"""Check the proposed identities on exact independent solutions.
Run python3 -B residuals.py next to independent.py.
"""
from independent import check,Q,product

def audit(a,b,H,L,mu,P,q,r,alpha):
    v,_=check(a,b,H,L,mu,P,q,r,alpha)
    V={k:alpha*w for k,w in v.items()}
    h,l=Q(H,mu),Q(L,mu)
    rho=1+(h+l+a+b)*(1-alpha)/alpha
    K=P-q
    T,d={b:r},{b:0}
    for j in reversed(range(b)):
        d[j]=(rho*T[j+1]+l*d[j+1])/(j+1)
        T[j]=T[j+1]+d[j]
        assert d[j]>d[j+1]
    X,A,B,G,R,S={},{},{},{},{},{}
    for j in range(b+1):
        R[j]=rho*T[j]+l*d[j]-j*d.get(j-1,0)
        assert R[j]>0 if j==0 else R[j]==0
        for i in range(a+1):
            if i<a:A[i,j]=V[i,j]-V[i+1,j]
            if j<b:
                B[i,j]=V[i,j]-V[i,j+1]
                assert B[i,j]<r
            if i<a:
                G[i,j]=A[i,j]-B[i,j] if j<b else max(A[i,j]-r,0)
                assert 0<=G[i,j]<=K
                if j: assert G[i,j-1]>=G[i,j]
            elif j<b:G[i,j]=K
            X[i,j]=A[i,j]-T[j] if i<a else K+B[a,j]-T[j] if j<b else P-r
    fees=set()
    for (i,j),x in X.items():
        f=rho+h+l+i+j
        absent=lambda vals:i*vals.get((i-1,j),0)+j*vals.get((i,j-1),0)
        high=P+V[i+1,j] if i<a else q+V[a,j+1] if j<b else V[a,b]
        low=r+V[i,j+1] if j<b else max(V[i,b],r+V[i+1,b]) if i<a else V[a,b]
        fees.add(h*high+l*low+absent(V)-(f-1)*V[i,j])
        if j<b:
            U=B[i+1,j] if i<a else B[a,j+1] if j+1<b else q
            W=B[i,j+1] if j+1<b else min(r,A[i,b]) if i<a else r
            assert f*B[i,j]==h*U+l*W+absent(B)
        if i<a and j<b:
            assert f*G[i,j]==h*G[i+1,j]+l*G[i,j+1]+absent(G)
            assert f*x==h*X[i+1,j]+l*X[i,j+1]+absent(X)-R[j]
        if i<a and j==b:
            y=X[i+1,j]
            theta=Q(max(-x,0)-max(-y,0),y-x) if y!=x else 0
            assert 0<=theta<=1
            assert (f-l+l*theta)*x==(h+l*theta)*y+absent(X)-R[j]
        if i==a and j<b and a:
            S[j]=rho*K+a*(K-G[a-1,j])-h*d[j]-R[j]+(j==b-1)*l*(r-q)
            assert f*x==(h+l)*X[a,j+1]+absent(X)+S[j]
            if j:assert S[j]>=S[j-1]
    assert len(fees)==1 and (alpha==1 or fees=={0})
    return len(X)

if __name__=='__main__':
    count=states=0
    for (m,n),(h,u,mu),(a,b,l),alpha in product(product(range(5),range(3)),[(1,1,1),(1,20,2),(40,30,1),(100,1,1),(0,1,1),(1,0,1)],[(1,0,1),(2,0,1),(4,1,3),(20,0,1),(10,1,9)],(Q(1,2),Q(199,200),Q(1))):
        states+=audit(m,n,h,u,mu,a,b,l,alpha)
        count+=1
    states+=audit(2,28,40,30,1,10,1,9,Q(199,200))
    print('Passed',count+1,'model checks at',states,'states')
