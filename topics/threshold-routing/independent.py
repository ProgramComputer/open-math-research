"""Rebuild the finite MDP from arrivals and completions and test threshold selectors.
Python 3, no dependencies. Rates and rewards are integers. alpha=1 selects gain.
"""
from fractions import Fraction as Q
from itertools import product

def linear(a):
    # Elimination without normalization until back substitution.
    n = len(a)
    for i in range(n):
        p = next(j for j in range(i,n) if a[j][i])
        a[p],a[i]=a[i],a[p]
        for j in range(i+1,n):
            if a[j][i]:
                f=Q(a[j][i],a[i][i])
                a[j][i:]=[v-f*w for v,w in zip(a[j][i:],a[i][i:])]
    x=[Q(0)]*n
    for j in reversed(range(n)):
        x[j]=Q(a[j][-1]-sum(u*v for u,v in zip(a[j],x)),a[j][j])
    return x

def check(m,n,hr,lr,mu,ha,hb,l,alpha):
    assert ha>=l>hb>=0 and mu>0 and min(hr,lr)>=0
    mass=hr+lr+(m+n)*mu
    states=list(product(range(m+1),range(n+1)))
    idx={p:i for i,p in enumerate(states)}
    outcomes={}
    low={}
    for s in states:
        i,j=s
        # Each outcome is (weight, reward, destination). Include alternative L-on-A.
        high=(hr,ha,(i+1,j)) if i<m else (hr,hb,(i,j+1)) if j<n else (hr,0,s)
        outcomes[s]=[high]+[(mu,0,(i-1,j) if t<i else s) for t in range(m)]+[(mu,0,(i,j-1) if t<j else s) for t in range(n)]
        low[s]={0:(lr,0,s)}
        if i<m:low[s][1]=(lr,l,(i+1,j))
        if j<n:low[s][2]=(lr,l,(i,j+1))

    policy=[0]*len(states)
    seen=set()
    while True:
        assert tuple(policy) not in seen
        seen.add(tuple(policy))
        mat=[]
        for k,s in enumerate(states):
            row=[0]*(len(states)+1+(alpha==1))
            if alpha==1:row[-2]=mass
            row[k]=mass
            for b,r,y in outcomes[s]+[low[s][policy[k]]]:
                row[-1]+=b*r
                row[idx[y]]-=b*alpha
            mat.append(row)
        if alpha==1:mat.append([1]+[0]*(len(states)+1))
        x=linear(mat)
        def score(s,a):
            _,r,y=low[s][a]
            return r+alpha*x[idx[y]]
        new=[max(low[s],key=lambda a:(score(s,a),a)) for s in states]
        if new==policy:break
        policy=new
    val=dict(zip(states,x))
    for k,s in enumerate(states):
        got=sum(b*(r+alpha*val[y]) for b,r,y in outcomes[s]+[low[s][policy[k]]])
        assert got==mass*(val[s]+(x[-1] if alpha==1 else 0))
        i,j=s
        if j<n:assert policy[k]==2
    g=[l+alpha*(val[i+1,n]-val[i,n]) for i in range(m)]
    assert [a>=0 for a in g]==sorted([a>=0 for a in g],reverse=True)
    return val,g

if __name__=='__main__':
    ts=ties=0
    counts={}
    for (m,n),(h,u,mu),(a,b,l),alpha in product(product(range(5),range(3)),[(1,1,1),(1,20,2),(40,30,1),(100,1,1),(0,1,1),(1,0,1)],[(1,0,1),(2,0,1),(4,1,3),(20,0,1),(10,1,9)],(Q(0),Q(1,2),Q(199,200),Q(1))):
        _,g=check(m,n,h,u,mu,a,b,l,alpha)
        ts+=1
        ties+=int(0 in g)
        k=sum(y>=0 for y in g)
        counts[k]=counts.get(k,0)+1
    print('Small models',ts,'exact ties',ties,'threshold counts',sorted(counts.items()))
    v,g=check(2,28,40,30,1,10,1,9,Q(199,200))
    print('Example 5.1', *(round(float(v[s])/10,3) for s in ((2,28),(1,28),(2,27),(1,27),(0,28))))
    print('Exact signs', *(int(u>=0) for u in g))
