from itertools import combinations as C, combinations_with_replacement, product
def local(n):
    vertices=range(n); edges=list(C(vertices,2)); full=(1<<n)-1
    edgebit=lambda i,j:1<<edges.index((i,j))
    tri=[sum(edgebit(i,j) for i,j in C(t,2)) for t in C(vertices,3)]
    bymask=[sum(edgebit(i,j) for i,j in edges if mask>>i&mask>>j&1) for mask in range(1<<n)]
    match=[(0,0)]
    for i,j in edges: match += [(ms|1<<i|1<<j, es|edgebit(i,j)) for ms,es in match if not (ms>>i|ms>>j)&1]
    from functools import lru_cache
    @lru_cache(None)
    def nu(mask):
        return max([1+nu(mask^t) for t in tri if mask&t==t],default=0)
    @lru_cache(None)
    def tau(mask):
        for t in tri:
            if t&mask==t:return 1+min(tau(mask^b) for b in [1<<i for i in range(len(edges))] if t&b)
        return 0
    for a in range(n+1):
        A=(1<<a)-1
        for b in range(a+1):
            for c in range(max(0,a+b-n),b+1):
                B=((1<<c)-1)|(((1<<(b-c))-1)<<a)
                best=(-100,None)
                for (m,e),(l,f) in product(match,repeat=2):
                    if (m&~A)|(l&~B)|(e&f):continue
                    p=nu(bymask[-1]^(e|f))
                    for X in range(1<<n):
                        if X&~(A^m):continue
                        for Y in range(1<<n):
                            if Y&~(B^l):continue
                            D=bymask[X]|bymask[Y]
                            gain=2*p-D.bit_count()-tau(bymask[-1]^D)-((A^m^X).bit_count()+(B^l^Y).bit_count())
                            if gain>best[0]:best=(gain,(m,l,e,f,p,X,Y))
                if best[0]<0:print("FAIL",n,a,b,c,*best)
if __name__=="__main__":
    for n in range(2,7):local(n);print("n",n)
