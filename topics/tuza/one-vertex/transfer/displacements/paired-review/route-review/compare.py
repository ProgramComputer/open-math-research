"""Explicit graph reconstructions for the seven routed inputs and four other cases.
The restricted family has unique labels, no waiting steps or sponsors, and at most
one eligible target. No supplied constructor is imported."""
from functools import cache
from orient import *
from enumerate_orders import transversal,packing

assert __debug__
def check(name,data,spec,orient):
    g=Graph(data)
    strict={word(n[:2]) for n in spec.split()}
    reverse=set(orient.split())
    assert valid(g,strict) and not strict&g.start.keys() and test(g,strict,reverse)
    leaves=strict|optional(g,strict)
    act={g.base[u]+a for u,a in g.head.items()}
    idle=g.exposed-g.head.keys()
    match=g.contacts-g.oc
    assert len(g.labels)==len(g.internal)
    assert len({t[:2] for t in match})==len(match)
    assert all(not g.ts[t]&act for t in match)
    # Requests sent to a candidate never meet a designation on these inputs.
    dirs={p:p[2]+p[int(p in reverse)] for p in variables(g,strict)}
    occupied=set().union(*(g.touch[t] for t in match))
    assert all(len(g.legs[u]&set(dirs.values()))<2 for u in occupied)
    def state(des):
        blocked=set().union(*(g.touch[t] for t in des))
        assert not blocked&optional(g,strict)
        assigned={t for t in g.internal if g.touch[t]&blocked}
        issued=defaultdict(set)
        for p,e in dirs.items():
            if any(l+p[0] in assigned for h,l in g.w[tuple(p)]):
                issued[e].add(word(p[:2]))
        return blocked,assigned,issued
    @cache
    def visit(des):
        blocked,assigned,issued=state(des)
        if des==match:
            return 1
        count=0
        for t in match-des:
            if any(g.ts[t]&{e} for e in issued):continue
            if any(not g.legs[u]&issued.keys() for u in idle&g.touch[t]):continue
            count+=visit(des|{t})
        assert count>0
        return count
    orders=visit(frozenset())
    blocked,assigned,issued=state(match)
    protected=strict&blocked
    assert len(protected)==len({g.parent[u] for u in protected})
    centers={g.parent[u] for u in protected}
    assert centers<=blocked
    for u in optional(g,strict):
        assert not (g.adj[u]&assigned) or len(g.adj[g.parent[u]]&assigned)>1
    assert all(g.touch[t]&leaves for t in g.collisions)
    targets=blocked&idle
    assert len(targets)<=1
    designated=set().union(*(g.ts[t] for t in match))
    rem={u:only(g.legs[u]-designated) for u in blocked}
    assert set(rem.values())&act=={rem[u] for u in blocked-targets}
    def rows(entries):
        return {t for t in g.internal if g.touch[t]<=entries and g.touch[t]&leaves<=protected}
    old=rows(blocked)
    live={t[2] for t in old}
    roots={u for u in blocked-leaves-targets if g.head[u] in live}
    options=[]
    if targets:
        target=only(targets)
        z=g.base[target]
        for u in roots:
            a=g.head[u]
            b=only(set(u)-{a})
            if word(u+z) not in g.ts or g.base[u]==z:
                continue
            t=a+b+z
            if rem[target]==z+a and z+b not in act:
                raise AssertionError("Unexpected straight path")
            if rem[target]==z+b and t in reverse:
                assert u in issued[z+b] and z+a not in act
                options.append((u,g.by_leg[z+a]))
        assert options
    # Unexposed contacts are covered directly and never need cancellations.
    ext=set()
    for u in g.base.keys()-g.exposed:
        requests=g.legs[u]&issued.keys()
        if requests:
            ext.add(only(requests))
        else:
            assert g.ordinary[u]
            ext.add(min(set.intersection(*(set(g.ts[t]) for t in g.ordinary[u]))))
    assert all(g.ts[t]&ext for t in g.oc-g.internal)
    D=len(blocked)-len(match)
    results=set()
    for u,d in options or [(None,None)]:
        preview=rows((blocked-targets)|{d}) if d else old
        assert old<=preview and preview<=assigned
        promoted=preview!=old
        if d:
            assert d not in blocked|leaves
        if promoted:
            assert len(options)==1 and g.head[d] in {t[2] for t in preview}
        graph=preview if promoted else old
        live={t[2] for t in graph}
        m=packing({t:g.ts[t] for t in graph})
        mcount=len(m)
        centerlegs={rem[v] for v in centers}
        core={t for t in graph if not g.touch[t]&centers}
        special=live-{t[2] for t in core}
        assert len(core)+len(centers)==len(graph)
        assert all(g.touch[t].isdisjoint(leaves) for t in core)
        avail={v for v in blocked-leaves-targets if g.head[v] in live}
        if promoted:
            avail.remove(u)
            avail.add(d)
        payments=set()
        for v in g.exposed-blocked:
            if promoted and v==d and g.head[d] in special:
                continue
            payments|=g.legs[v]&act
            incoming=g.legs[v]&issued.keys()
            if len(incoming)==2:
                assert v in idle
                needed={e for e in incoming if issued[e]&avail}
                if len(needed)==2:
                    common=only({only(set(b)-set(v)) for e in incoming for b in issued[e]})
                    payments.add(g.base[v]+common)
                else:
                    payments.update(needed)
            else:
                payments.update(incoming)
        commonbase=set(g.base)|ext|{t[:2] for t in match}
        base=commonbase|{e for e in act if g.by_leg[e] not in blocked|{d}}
        base|=centerlegs|transversal([g.ts[t]-{t[:2]} for t in core])
        assert base<=g.f|g.x and all(e&base for e in g.tx.values())
        assert len(base)<=2*g.q-D-bool(d)+2*mcount-len(live)-len(centers)+len(special)
        comp={g.native[v] for v in g.base.keys()-blocked}|match|m
        if promoted:
            comp.remove(g.native[d])
            comp.add(word(u+g.base[target]))
        assert comp<=g.ts.keys() and len(comp)==g.q-D+mcount
        assert len(set().union(*(g.ts[t] for t in comp)))==3*len(comp)
        # All minimum provisional payments. A single target with two
        # different sources forces the payment at the target.
        vertex=[set()] if promoted or not options else [targets]+([{u}] if len(options)==1 else [])
        for vc in vertex:
            dropped={v for v in avail-vc if g.head[v] not in special}
            assert not triangles(dropped)
            assert not any(g.ts[t]&dropped for t in comp)
            spoke=(commonbase-dropped)|payments|{side('x',a) for a in live-special}
            spoke|={rem[v] for v in blocked-targets if g.head[v] in live-special}
            spoke|={e for e in centerlegs if e[1] in special}
            if promoted or targets&vc:
                spoke.add(rem[target])
            assert spoke<=g.f|g.x and all(e&spoke for e in g.tx.values())
            assert len(spoke)<=2*g.q-D+len(live)+bool(d)+len(centers)-len(special)
            assert len(spoke)+len(base)<=4*g.q
            if name=='blocked special':
                assert special=={'b'} and vc==targets and len(options)==2
                missed={t for t,e in g.tx.items() if not (spoke-{rem[target]})&e}
                assert missed==words('abT ebT')
            if name=='joint displaced':
                assert d=='ac' and targets=={'be'} and len(options)==2
                assert g.legs[d]<=issued.keys() and not any(issued[e]&avail for e in g.legs[d])
            results.add((int(promoted),len(comp),len(spoke),len(base)))
    print(f'{name:21}',g.q,orders,len(options),sorted(results))

if __name__=='__main__':
    for name,args in (inputs|mix).items():
        check(name,*args)
