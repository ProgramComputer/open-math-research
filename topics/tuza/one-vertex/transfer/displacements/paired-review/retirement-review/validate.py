"""Inspect final states of both supplied procedures, testing edges and invariants separately."""
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
from collections import Counter
from hypotheses import *
from enumerate_orders import transversal
import retire,resolve

assert __debug__

def normalized(items):
    return {''.join(t) for t in items}

def check(g,chosen,runner,criteria,n=3):
    soft,B,_=criteria
    leaf=chosen|soft
    reverse={t:u for u,t in g.native.items()}
    seen=Counter()
    def inspect(frame,event,value):
        if (event!="return" or value is None or frame.f_code.co_name!="run"
                or frame.f_code.co_filename!=runner.__file__):
            return
        v=frame.f_locals
        def owner(z):return reverse[''.join(z)]
        def owners(seq):return {owner(z) for z in seq}
        def steps(key):
            return {owner(u):(owner(w),''.join(i),''.join(t)) for u,(w,i,t) in v[key].items()}
        assert owners(v['leaves'])==leaf
        assert {owner(u):{''.join(e)[1] for e in vs} for u,vs in v['joint'].items()}==B
        if runner==resolve:
            assert owners(v['soft'])==soft
        S,T,C=(normalized(v[k]) for k in ('sm','bm','compare'))
        for cover in S,T:
            assert cover<=g.f|g.x and all(cover&e for e in g.tx.values())
        assert C<=g.ts.keys()
        assert len(set().union(*(g.ts[t] for t in C)))==3*len(C)
        H,J=normalized(v['residual']),normalized(v['enlarged'])
        assert H<=J<=g.base.keys() and not (H&chosen)
        jt=triangles(J)
        jtpack=rank(jt)
        assert len(S)+len(T)<=4*g.q+len(transversal(jt.values()))-2*jtpack
        assert len(jt.keys()&C)==jtpack
        assert all(not g.ts[t]&J for t in C-jt.keys())

        des=normalized(v['des'])
        assert des<=C and len(des)==len({t[:2] for t in des})
        blocked=set().union(*(g.touch[t] for t in des))
        assert blocked==owners(v['blocked'])
        assert len(blocked)==len({g.base[u] for u in blocked})
        labels=normalized(v['assign'].values())
        assert labels<=g.internal and len({t[:2] for t in labels})==len(labels)
        assert all(g.adj[g.parent[u]]&labels&g.start[u] for u in chosen&g.start.keys())
        supported=set().union(*(g.touch[t] for t in labels))-leaf
        assert owners(v['supp'])==supported
        reserved={owner(c):owner(u) for c,u in v['shield'].items()}
        protected=set(reserved.values())
        assert protected<=leaf and len(reserved)==len(protected)
        assert all(g.parent[u]==c and g.adj[u]<=labels for c,u in reserved.items())
        guards=(supported|protected)&blocked
        perm=steps('paths')
        wait=steps('waiting')
        temp=steps('temp')
        allsteps=perm|wait|temp
        assert len(allsteps)==len(perm)+len(wait)+len(temp)
        targets={s[0] for s in allsteps.values()}
        assert targets<=blocked-guards and len(allsteps)==len(targets)
        assert not (chosen&allsteps.keys())
        assert all(t in C for _,_,t in perm.values())
        def disp(ss):
            return {g.by_leg[i] for w,i,t in ss.values() if i in g.by_leg}
        pd=disp(perm)
        missed=disp(wait|temp)
        assert (pd|missed).isdisjoint(blocked)
        assert protected<=blocked|pd and (pd&leaf)<=protected
        for z in (blocked&leaf)-protected:
            c=g.parent[z]
            if c not in reserved:
                assert c not in blocked|pd|missed and g.base[c] in {g.base[u] for u in guards}
        for z in missed&leaf:
            assert g.parent[z] in reserved or g.parent[z] not in blocked|pd|missed
        assert not (missed&reserved.keys())
        def row_edges(ss):
            listed=(blocked-{s[0] for s in ss.values()})|disp(ss)
            edges={t for t in g.internal if g.touch[t]<=listed and g.touch[t]&leaf<=protected}
            return listed,edges
        listed,rows=row_edges(perm)
        assert rows==normalized(v['old'])==row_edges(allsteps)[1] and rows<=labels
        live={t[2] for t in rows}
        assert live==v['live']
        for c,u in reserved.items():
            if c in listed or g.head[c] in live:
                assert only(g.adj[u]) in C
            if c in listed:
                assert only(g.adj[u]) in rows
        swaps={c for c in reserved.keys()-listed if g.head[c] in live}
        assert swaps==owners(v['center_swap'])
        sponsors=owners(v['sponsors'])
        assert not sponsors&(reserved.keys()|pd|missed|blocked)
        assert normalized(v['sponsors'].values())<=C
        assert all(g.native[c] not in C for c in sponsors|swaps)
        roots={u for u in blocked&supported if g.head[u] in live}
        assert roots==owners(v['roots'])
        restorations={u for u in soft&listed if g.head[u] in live and g.adj[u]<=labels
                      and len(g.adj[g.parent[u]]&labels)==1}
        assert restorations<=protected
        pool=roots|(pd-leaf)|swaps|sponsors|restorations
        stale=(perm.keys()|wait.keys())-pool
        assert stale<=soft&protected
        if runner==resolve:
            assert restorations==owners(v['restored']) and stale==owners(v['stale'])
        available=pool-perm.keys()-wait.keys()
        assert available==owners(v['avail']) and H<=available
        assert len(C)==g.q-len(blocked)+len(des)+len(perm)-len(pd)+v['m']+jtpack
        seen[len(stale),len(stale&wait.keys()),len(wait),len(missed&leaf),
             len(leaf&targets),len(leaf&pd),len(swaps),len(sponsors),len(restorations),
             len(J-H)//2,len(C),len(S),len(T)]+=1

    strict=' '.join(u+g.base[u] for u in sorted(chosen))
    prior=sys.getprofile()
    try:
        with redirect_stdout(StringIO()):
            sys.setprofile(inspect)
            runner.check("test",g.data[:3],g.data[3],tries=n,retired=strict)
    finally:
        sys.setprofile(prior)
    assert sum(seen.values())==n
    return seen

if __name__=="__main__":
    tests=Counter()
    flags=Counter()
    used=set()
    for name,(data,strict) in (R|Q|MIX).items():
        if data in used:
            continue
        used.add(data)
        g=Graph(data)
        designated={word(z[:2]) for z in strict.split()}
        choices={frozenset(s) for n in range(3) for s in combinations(sorted(g.singleton),n)}
        choices.add(frozenset(designated))
        previous=Counter(tests)
        for s in sorted(choices,key=lambda v:(len(v),sorted(v))):
            for runner in (retire,resolve):
                criteria=g.check(s,runner==resolve)
                if criteria is None:
                    continue
                try:
                    seen=check(g,s,runner,criteria,n=24 if s==designated or not s else 2)
                except Exception:
                    print("Failed",name,runner.__name__,sorted(s))
                    raise
                tests[runner.__name__]+=sum(seen.values())
                flags.update(seen)
        print(f"{name:21}",tests['retire']-previous['retire'],tests['resolve']-previous['resolve'],flush=True)
    print('graphs',len(used),'runs',sum(tests.values()),dict(tests))
    print('positive feature counts',*[sum(y for x,y in flags.items() if x[i]) for i in range(10)])
    assert any(x[1] for x in flags)
