"""Independent finite audit of packed.md, based on the earlier independent
joint review. These fixtures have only clean contacts, no external ordinary
payments and at most one provisional target. The solver checks these restrictions.
"""
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations,product
from fixtures import provided,test,parse,rank,triangles
from enumerate_orders import word,only,side,transversal,packing

assert __debug__

def all_min(edges):
    edges=list(edges)
    pool=sorted(set().union(*edges))
    k=len(transversal(edges))
    for choice in combinations(pool,k):
        if all(set(choice)&e for e in edges):
            yield set(choice)

def solve(name, data):
    f,m,x,h,ends,base,_ = parse(data)
    q = len(base)
    assert [rank(triangles(g)) for g in (f,f-m,(f-m)|x)] == [q]*3
    ts, tx = triangles(f), triangles(f|x)
    assert all(set(t)&h for t in ts)
    native = {u:word(u+z) for u,z in base.items()}
    legs = {u:ts[t]-{u} for u,t in native.items()}
    owner = {e:u for u in base for e in legs[u]}
    assert len(owner)==2*q
    contacts = {t for t in ts if len(set(t)&h)==1}
    om = {t for t in contacts if t[:2] not in m}
    assert all(set(t[:2])<=ends for t in om)  # no exterior payments in this family
    sides = {t:ts[t]-{t[:2]} for t in contacts}
    incident = {t:{owner[e] for e in sides[t] if e in owner} for t in contacts}
    assert all(incident.values()) and all(len(incident[t])==2 for t in om)
    active = set().union(*(sides[t] for t in om))
    assert all(len(active & legs[u])<=1 for u in base)
    tail = {u:e[1] for e,u in owner.items() if e in active}
    idle = base.keys()-tail.keys()
    hard = {t for t in contacts-om if not sides[t]&active}
    alts = {u:{z for z in set("".join(f))-h-{base[u]} if word(u+z) in ts} for u in base}
    # All witnesses are clean in these examples. Test 2 has no relevant contact.
    possible = defaultdict(set)
    for t in om:
        for u in incident[t]:
            a = tail[u]
            b = only(set(u)-{a})
            j = only(set(only(incident[t]-{u}))-{a})
            for z in alts[u]:
                assert z not in t and base.get(side(b,j))!=z
                assert z+a in owner
                v = owner[z+a]
                assert not (legs[v]-{z+a})&active
                possible[z+a].add((t[:2],u,z+b))
    candidates = defaultdict(set)
    for v in base:
        e,w = legs[v]
        for (j,u,ei),(k,p,wi) in product(possible[e],possible[w]):
            if j!=k:
                assert ei==wi and v in idle
                if ei in owner:
                    partner=only(set(owner[ei])-{ei[1]})
                    for a in v:
                        barred = {side(a,ei[1]),side(a,partner)}
                        assert all(incident[t]!=barred for t in om)
                candidates[v].add(ei)
    assert candidates and any(incident[t]&candidates.keys() for t in hard)

    def displacements(links):
        return {owner[i] for u,v,i in links if i in owner}

    @cache
    def visit(des,assigned,perm,waiting,covered,released):
        used = {t[:2] for t in des}
        blocked = set().union(*(incident[t] for t in des))
        assert len(used)==len(des) and len({base[u] for u in blocked})==len(blocked)
        # Enumerate every fresh label assignment, retaining earlier ones.
        pending = defaultdict(list)
        for t in om:
            if incident[t]&blocked and t[:2] not in {a[:2] for a in assigned}:
                pending[t[:2]].append(t)
        if pending:
            out = Counter()
            for choice in product(*pending.values()):
                out.update(visit(des,assigned|frozenset(choice),perm,waiting,covered,released))
            return out
        assert len({t[:2] for t in assigned})==len(assigned)
        sup = set().union(*(incident[t] for t in assigned))
        req = defaultdict(dict)
        for u in sup:
            for z in alts[u]:
                a = tail[u]
                req[z+a][u] = z+only(set(u)-{a})
        flex = {v for v in candidates if all(len(req[e])<=1 and
                all(incoming in candidates[v] for incoming in req[e].values()) for e in legs[v])}
        dual = {v for v in base if all(req[e] for e in legs[v])}
        assert dual<=flex
        common = {v:only({i for e in legs[v] for i in req[e].values()}) for v in dual}
        designlegs = set().union(*(sides[t] for t in des))
        rem = {u:only(legs[u]-designlegs) for u in blocked}
        links = perm|waiting
        outgo,targets = {u for u,v,i in links},{v for u,v,i in links}
        assert len(outgo)==len(targets)==len(links)
        assert targets<=blocked-sup
        for u,v,i in links:
            assert req[rem[v]][u]==i and i not in active and word(u+base[v]) in ts
        assert {owner[e] for e in designlegs if req[e]}<=(targets|covered)&dual

        def rows(edges):
            assert len({v for u,v,i in edges})==len(edges)
            listed={rem[v] for v in blocked-{v for u,v,i in edges}}
            for u,v,i in edges:
                if i in owner:
                    assert owner[i] not in blocked
                    listed.update(legs[owner[i]]-{i})
            assert len(listed)==len({e[0] for e in listed})
            return {t:sides[t] for t in om if sides[t]<=listed}

        def advance(options):
            preview=rows(links|options)
            seen=set().union(*preview.values())
            take=frozenset(z for z in waiting|options if
                z[2] not in owner or seen&legs[owner[z[2]]])
            if take:
                assert rows(perm|take)==preview
                return visit(des,assigned|frozenset(preview),perm|take,waiting-take,covered,released)
            assert preview==rows(perm)
            return None

        promoted=advance(frozenset())
        if promoted is not None:
            return promoted
        canceled={z for z in waiting if z[1] not in flex}
        if canceled:
            return visit(des,assigned,perm,waiting-canceled,covered,released+len(canceled))
        covered=covered&flex
        graph=rows(perm)
        assert graph.keys()<=assigned
        live = {t[2] for t in graph}
        roots = {u for u in blocked&sup if tail[u] in live}
        displaced = displacements(perm)
        assert displaced<=sup and all(tail[u] in live for u in displaced)
        assert outgo<=roots|displaced
        avail=(roots|displaced)-outgo
        g=len(perm)-len(displaced)
        assert len(avail)==len(roots)-g-len(waiting)
        children = []
        for t in hard:
            if t[:2] in used:
                continue
            now=set()
            for e in sides[t]:
                if e not in owner:
                    continue
                v = owner[e]
                other = only(legs[v]-{e})
                if v in flex:
                    if not avail&req[other].keys():
                        break
                    u = only(req[other])
                    now.add((u,v,req[other][u]))
                elif req[e] or (v in idle and not req[other]):
                    break
            else:
                assert len({r[0] for r in now})==len(now)
                free={z for z in now if z[2] not in owner}
                keep={z[1] for z in now if z[2] in active}
                wait={z for z in now-free if z[1] not in keep}
                children.append((des|{t},assigned,perm|free,waiting|wait,covered|keep,released))
        if children:
            count = Counter()
            for child in children:
                count.update(visit(*child))
            return count
        options = []
        for u,v in product(avail,blocked-sup-targets-covered):
            if rem[v][1]!=tail[u] or base[v] not in alts[u]:
                continue
            i = base[v]+only(set(u)-{tail[u]})
            if i not in active:
                options.append((u,v,i))
        assert len({s[1] for s in options})<=1
        result = Counter()
        for provisional in options or [None]:
            temp=frozenset({provisional}) if provisional else frozenset()
            promoted=advance(temp)
            if promoted is not None:
                result.update(promoted)
                continue
            omitted=displacements(links|temp)
            assert len(omitted)==len(links|temp)-g
            vc_options = [{provisional[1]}] if provisional else [set()]
            if len(options)==1:
                vc_options.append({provisional[0]})
            for vc in vc_options:
                # The two covers at termination.
                paid, spare = set(), set()
                ignored = 0
                for v in base.keys()-blocked:
                    if v in flex:
                        due = {e for e in legs[v] if avail&req[e].keys()}
                        ignored += sum(bool(req[e]) and e not in due for e in legs[v])
                        if len(due)==2:
                            paid.add(common[v])
                        elif due:
                            paid.update(due)
                        else:
                            spare.add(v)
                    else:
                        need = {e for e in legs[v] if req[e] or e in active}
                        assert len(need)<=1
                        paid.update(need)
                        if not need:
                            spare.add(v)
                for t in contacts-om:
                    if t[:2] not in used and not ts[t]&paid:
                        assert t in hard and spare&incident[t]
                        paid.add(t[:2])
                assert len(paid)<=q-len(blocked)
                res = avail-vc
                spoke = (base.keys()-res)|used|paid|{side(a,'x') for a in live}
                spoke.update(rem[v] for v in roots | (vc&blocked))
                spoke.update(common.get(v,rem[v]) for u,v,i in perm)
                extra={}
                expected=set(triangles(res))
                for u,v,i in waiting:
                    a=only(set(v)-set(u))
                    alt=word(a+i)
                    if alt in tx and not tx[alt]&spoke:
                        assert side(a,i[1]) in res
                        assert {u,v}.isdisjoint(extra.keys()|res)
                        extra[u]=extra[v]=i
                        expected.add(alt)
                assert {t for t in tx if not tx[t]&spoke}==expected
                enlarged=res|extra.keys()
                jtri=triangles(enlarged)
                jp=packing(jtri)
                rowvc,rowpack=transversal(graph.values()),packing(graph)
                assert len(rowvc)<=2*len(rowpack)-len(live)
                basepay={e for e in active if owner[e] not in blocked|omitted}
                basepay|={t[:2] for t in hard if t[:2] not in used}
                assert len(basepay)<=q-len(blocked)-len(omitted)
                basecover=base.keys()|used|basepay|rowvc
                assert basecover<=f|x and all(basecover&s for s in tx.values())
                comp=set(des)|{native[v] for v in base.keys()-blocked-displaced}
                comp |= {word(u+base[v]) for u,v,i in perm}
                comp |= rowpack
                assert all(not ts[t]&enlarged for t in comp)
                comp |= jp
                assert comp<=ts.keys()
                assert len(set().union(*(ts[t] for t in comp)))==3*len(comp)
                D,p,k,l,w=len(blocked)-len(des),len(perm),len(live),len(vc),len(waiting)
                assert len(comp)==q-D+g+len(rowpack)+len(jp)<=q
                assert len(spoke)<=2*q-D+k+p+g+l+w
                assert len(basecover)<=2*q-D-p+g-l+2*len(rowpack)-k-w
                sizes=set()
                for jc in all_min(jtri.values()):
                    final=spoke|{extra.get(e,e) for e in jc}
                    assert final<=f|x and all(final&s for s in tx.values())
                    assert len(final)+len(basecover)<=4*q+len(jc)-2*len(jp)
                    sizes.add(len(final))
                assert sizes
                if name=="bridge":
                    assert set(jtri)=={"abc","akm","ack"} and len(jp)==2
                if name=="shared":
                    assert set(jtri)=={"abc","bcd"} and len(jp)==1
                if name in {"two wait","plus ordinary"}:
                    assert p==2 and w==0
                result[p,w,released,len(covered),l,len(extra)//2,len(jtri),len(jp),
                       len(comp),tuple(sorted(sizes)),len(basecover)]+=1
        return result

    result=visit(frozenset(),frozenset(),frozenset(),frozenset(),frozenset(),0)
    assert result
    print(name,"rank",q,"states",visit.cache_info().misses,"choices",sum(result.values()))
    for key,number in sorted(result.items()):
        print(" ",*key,"count",number)
    visit.cache_clear()
    return sum(result.values())

if __name__=="__main__":
    print("total",sum(solve(n,c) for n,c in (provided|test).items()))
