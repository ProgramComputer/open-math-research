"""Small rational checks against the original transition rules."""
from fractions import Fraction as Q
from itertools import product


def solve(a,b,h,l,P,q,r,D,t):
    ids={(i,j):i*(b+1)+j for i in range(a+1) for j in range(b+1)}
    n=len(ids)
    M=[[Q(0)]*(n+1) for _ in ids]
    for (i,j),k in ids.items():
        row=M[k]
        row[k]=Q(D)
        def jump(rate,s,reward=0):
            row[k]+=rate
            row[ids[s]]-=rate
            row[n]+=rate*reward
        if i: jump(i,(i-1,j))
        if j: jump(j,(i,j-1))
        if i<a: jump(h,(i+1,j),P)
        elif j<b: jump(h,(i,j+1),q)
        if j<b: jump(l,(i,j+1),r)
        elif i<t: jump(l,(i+1,j),r)
        if not D: row[0]=Q(1)
    for k in range(n):
        p=next(i for i in range(k,n) if M[i][k])
        M[k],M[p]=M[p],M[k]
        row=M[k]=[x/M[k][k] for x in M[k]]
        for i in range(n):
            if i!=k and M[i][k]:
                M[i]=[x-M[i][k]*y for x,y in zip(M[i],row)]
    c=M[0][n] if not D else Q(0)
    if not D: M[0][n]=Q(0)
    V={s:M[k][n] for s,k in ids.items()}
    A={(i,j):v-V[i+1,j] for (i,j),v in V.items() if i<a}
    B={(i,j):v-V[i,j+1] for (i,j),v in V.items() if j<b}
    if any((A[i,b]>r if i<t else A[i,b]<r) for i in range(a)): return False
    rho=1+D
    K=P-q
    T=[Q(0)]*(b+1); T[b]=Q(r)
    d=[Q(0)]*(b+1)
    for j in reversed(range(1,b+1)):
        d[j-1]=(rho*T[j]+l*d[j])/j
        T[j-1]=T[j]+d[j-1]
    R=[rho*T[j]+l*d[j]-j*d[j-1] for j in range(b+1)]
    G={(i,j):A[i,j]-B[i,j] for i,j in ids if i<a and j<b}
    for i in range(a):
        G[i,b]=max(A[i,b]-r,0)
        for j in range(b):
            assert K>=G[i,j]>=G[i,j+1]>=0
    X={(i,j):((A[i,j] if i<a else K+B[i,j] if j<b else P)-T[j]) for i,j in ids}
    prev=None
    for (i,j),v in V.items():
        if j<b: assert B[i,j]<=r
        H=P+V[i+1,j] if i<a else q+V[i,j+1] if j<b else v
        L=max([v]+([r+V[i+1,j]] if i<a else [])+([r+V[i,j+1]] if j<b else []))
        assert c+(D+h+l+i+j)*v==h*H+l*L+i*V.get((i-1,j),0)+j*V.get((i,j-1),0)
        if i==a and j==b: continue
        val=X[i,j]
        rhs=i*X.get((i-1,j),0)+j*X.get((i,j-1),0)-R[j]
        if i<a and j<b:
            rhs+=h*X[i+1,j]+l*X[i,j+1]
        elif i<a:
            y=X[i+1,b]
            rhs+=h*y+l*(val+max(-val,0)-max(-y,0))
        elif a:
            extra=rho*K+a*(K-G[a-1,j])-h*d[j]+(l*(r-q) if j==b-1 else 0)
            assert prev is None or prev<=extra-R[j]
            prev=extra-R[j]
            rhs+=(h+l)*X[a,j+1]+extra
        else: continue
        assert (rho+h+l+i+j)*val==rhs
    return True


n=0
for a,b,(h,l),(P,q,r),D in product(range(4),range(4),[(4,1),(7,8),(0,2),(2,0),(0,0)],
                                  [(2,0,2),(5,1,3),(11,0,1)],[Q(0),Q(1,3),Q(9)]):
    if a+b==0: continue
    assert any(solve(a,b,h,l,P,q,r,D,t) for t in range(a+1))
    n+=1
print(n,"instances passed exact Bellman, substitution, reference-profile and cutoff checks")
