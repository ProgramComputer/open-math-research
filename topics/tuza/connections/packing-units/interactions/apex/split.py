from itertools import combinations,product
for n in [4,5]:
    edges=list(combinations(range(n),2))
    protected=[(0,1),(0,2),(1,2)]
    if n==5: protected += [(0,3),(0,4),(3,4)]
    pairs=[x for x in edges if x not in protected]
    opts=[[()] + [(y,) for y in range(n) if y!=x] + [e for e in pairs if x not in e] for x in range(n)]
    def feas(o,e):
        for a,b in edges:
            if (a in e)==(b in e): continue
            if any(x not in e if a in e else x in e for x in o[a] if x!=b) and any(y not in e if b in e else y in e for y in o[b] if y!=a):
                return False
        return True
    fails=[o for o in product(*opts) if not any(feas(o,e) for e in edges)]
    print(n,len(fails))
    if fails:
        mi=min(sum(len(x) for x in o) for o in fails)
        print(mi, [x for x in fails if sum(len(t) for t in x)==mi][:10])
