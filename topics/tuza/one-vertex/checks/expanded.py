"""Independent separation test on individual vertices, 26 December 2026."""
from itertools import combinations, product
from collections import defaultdict, Counter

def build(m):
    adj = defaultdict(set)
    hubs = set()
    def join(a,b):
        for u,v in product(a,b):
            assert u != v
            adj[u].add(v)
            adj[v].add(u)
    for i in range(2):
        A = list(range(i*(3*m+1), (i+1)*(3*m+1)))
        first = A[:m+1]
        L, R = A[m+1:2*m+1], A[2*m+1:]
        join(first,L)
        join(first,R)
        join(L,R)
        join(['x'],first+L)
        join(['y'],first+R)
        join(hubs,first[:2])
        hubs.update(first[:2])
    join(['z'], list(adj))
    return adj, hubs

def bipartite(adj, S):
    colors={}
    for u in S:
        if u in colors: continue
        colors[u] = 0
        queue = [u]
        while queue:
            v = queue.pop()
            for w in S & adj[v]:
                if w not in colors:
                    queue.append(w)
                    colors[w] = 1-colors[v]
                elif colors[w] == colors[v]: return False
    return True

def test_marks(adj, hubs):
    V=set(adj)
    H=V-{'z'}
    marks = {u for u in H if not bipartite(adj,H&adj[u])}
    assert marks == hubs
    bad=0
    for u,v in combinations(marks,2):
        if v in adj[u]:
            bad+=1
            base_common = H&adj[u]&adj[v]
            assert base_common=={'x','y'}
            for center,exc in product([u,v],base_common):
                assert bipartite(adj, (adj[center]&H)-{exc})
    assert bad==4
    for exc in V | {None}:
        F=V-{exc}
        marks={u for u in F if not bipartite(adj,F&adj[u])}
        if exc!='z':
            assert F==marks
        while True:
            old=len(marks)
            for a,b in combinations(marks.copy(),2):
                if a in adj[b]:
                    marks|=adj[a]&adj[b]&F
            if old==len(marks): break
        assert F==marks

def external_expansion(adj,c):
    # Enumerate all nonempty X in the actual link, inducing maximum degree <= 1.
    # Check external neighbor count is > |X|, a necessary obstruction to
    # any matching-endpoint witness (see activation-review.md).
    S=adj[c]
    N={v: adj[v]&S for v in S}
    def grow(X, rest):
        while rest:
            u=rest.pop()
            neighbors = N[u]&X
            if len(neighbors)>1 or any(N[v]&X for v in neighbors): continue
            Y=X|{u}
            yield len(set.union(*(N[v] for v in Y))-Y)-len(Y)
            yield from grow(Y,rest.copy())
    score=Counter(grow(set(),S.copy()))
    return len(S), min(len(l) for l in N.values()), sum(score.values()), min(score)

if __name__=='__main__':
    for m in [3,4,5,6]:
        adj,hubs=build(m)
        test_marks(adj,hubs)
        print('m, vertices, edges, markings passed',m,len(adj),sum(map(len,adj.values()))//2)
        if m==4:
            rows=Counter(external_expansion(adj,v) for v in adj)
            print('count, link order, min. degree, nonempty X, min. surplus')
            for row in sorted(rows):
                print(rows[row],*row)
                assert row[-1]>=1
            print('total pairs',sum(k[2]*v for k,v in rows.items()))
