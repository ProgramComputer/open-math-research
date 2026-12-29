"""Independent verification of the deferred-designation examples, Python 3.10+.

The solver checks and exploits restrictions on these examples. All ordinary
contacts are internal and clean. There are no sponsors or nonfree permanent
displacements. After designation closure at most one provisional target exists.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from audit import add, bad, parse, rank, side, triangles, pairs

assert __debug__

fixture = {
  "boundary": bad,
  "early": ("abR ahP bcS ckQ acT ghW gkV ayU yzJ dbA ebB dnC enD",
            "RP SQ WV UJ AC BD", "RA SB PW QV TU JF CD", "bT"),
  "two-single": ("abR ahP bcS ckQ acT bjI jzJ cvG cwH gvK gwL alA amB dlC dnD adU flE fnF",
                 "RP SQ IJ GH KL AB CD EF", "SI RQ PJ GK HL CE DF AO BV TU", "bT lU"),
  "two-dual": ("cbS cdE ceF abR ajP aqI idA ieB ijC iqD acT akK alL kmM mnN amU olO onQ",
               "SE EF RP PI AB CD KL MN OQ", "SR AE BF PC ID KM LO NQ TU", "bT kU"),
  "becomes-fixed": ("abR ajV adP ahQ ckP cbQ acT alA amB olC omD cyU yzI",
                    "RV PQ AB CD UI", "RZ VW PX QY TU AC BD IF", "bT dT dX bZ"),
  "packed-second": ("abR ajV adP ahQ ckP cbQ acT alA amB olC omD cyU yzI diT",
                    "RV PQ AB CD UI", "RZ VW PX QY TU AC BD IF", "bT dX bZ"),
  "compete": add(bad, ("dbD diE cdL drM rsN", "DE MN", "DZ EG LM NO", "bL bZ")),
  "compete-live": add(bad, ("dbD diE cdL drM rsN dlA dmB olC omK", "DE MN AB CK",
                            "DZ EG LM NO AC BK", "bL bZ")),
}

def word(s):
    return "".join(sorted(s))

def only(s):
    e, = s
    return e

def transversal(edges):
    pool = sorted(set().union(*edges))
    for k in range(len(pool)+1):
        for choice in combinations(pool,k):
            if all(set(choice)&e for e in edges):
                return set(choice)
    raise AssertionError

def packing(faces):
    for i in reversed(range(len(faces)+1)):
        for choice in combinations(sorted(faces),i):
            if len(set().union(*(faces[t] for t in choice)))==sum(len(faces[t]) for t in choice):
                return set(choice)
    raise AssertionError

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
    candidates = set()
    for v in base:
        e,w = legs[v]
        for (j,u,ei),(k,p,wi) in product(possible[e],possible[w]):
            if j!=k:
                assert ei==wi and ei not in owner and v in idle
                candidates.add(v)
    assert candidates
    assert any(incident[t]&candidates for t in hard)
    witnesses_seen = set()
    terminal_des = set()

    @cache
    def visit(des,assigned,steps):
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
                out.update(visit(des,assigned|frozenset(choice),steps))
            return out
        assert len({t[:2] for t in assigned})==len(assigned)
        sup = set().union(*(incident[t] for t in assigned))
        req = defaultdict(dict)
        for u in sup:
            for z in alts[u]:
                a = tail[u]
                req[z+a][u] = z+only(set(u)-{a})
        flex = {v for v in candidates if all(len(req[e])<=1 and
                all(incoming not in owner for incoming in req[e].values()) for e in legs[v])}
        dual = {v for v in base if all(req[e] for e in legs[v])}
        assert dual<=flex
        common = {v:only({i for e in legs[v] for i in req[e].values()}) for v in dual}
        designlegs = set().union(*(sides[t] for t in des))
        rem = {u:only(legs[u]-designlegs) for u in blocked}
        outgo,targets = {s[0] for s in steps}, {s[1] for s in steps}
        assert len(outgo)==len(targets)==len(steps)
        assert targets<=blocked-sup
        for u,v,e,i,mode in steps:
            assert rem[v]==e and i not in owner and req[e][u]==i
            assert word(u+base[v]) in ts
        assert {owner[e] for e in designlegs if req[e]}<=targets&dual
        listed = {rem[v] for v in blocked-targets}
        rows = {t:sides[t] for t in om if sides[t]<=listed}
        live = {t[2] for t in rows}
        roots = {u for u in blocked&sup if tail[u] in live}
        assert outgo<=roots
        avail = roots-outgo
        assert len(avail)==len(roots)-len(steps)
        # Test all eligible contacts using this refreshed availability.
        children = []
        for t in hard:
            if t[:2] in used:
                continue
            now = set()
            for e in sides[t]:
                if e not in owner:
                    continue
                v = owner[e]
                other = only(legs[v]-{e})
                if v in flex:
                    if not avail&req[other].keys():
                        break
                    u = only(req[other])
                    now.add((u,v,other,req[other][u],"D" if v in dual else "S"))
                elif req[e] or (v in idle and not req[other]):
                    break
            else:
                assert len({r[0] for r in now})==len(now)
                children.append((des|{t},assigned,steps|now))
        if children:
            count = Counter()
            for child in children:
                count.update(visit(*child))
            return count
        terminal_des.add(des)
        # All remaining provisional matching edges, irrespective of requests.
        options = []
        for u,v in product(avail,blocked-sup-targets):
            if rem[v][1]!=tail[u] or base[v] not in alts[u]:
                continue
            i = base[v]+only(set(u)-{tail[u]})
            if i not in active:
                options.append((u,v,rem[v],i,"P"))
        assert len({s[1] for s in options})<=1
        # Any maximum matching here consists of one option or the empty set.
        result = Counter()
        for provisional in options or [None]:
            omitted = set()
            if provisional:
                u,v,e,i,_ = provisional
                if i not in owner:
                    result.update(visit(des,assigned,steps|{provisional}))
                    continue
                displacement = owner[i]
                assert displacement not in blocked and displacement in idle
                omitted.add(displacement)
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
                spoke.update(common.get(v,rem[v]) for v in targets)
                head = triangles(res)
                assert {t for t in tx if not tx[t]&spoke}==head.keys()
                hc,hp = transversal(head.values()),packing(head)
                spoke.update(hc)
                rowvc, rowpack = transversal(rows.values()),packing(rows)
                assert len(rowvc)<=2*len(rowpack)-len(live)
                basepay = {e for e in active if owner[e] not in blocked|omitted}
                basepay |= {t[:2] for t in hard if t[:2] not in used}
                assert len(basepay)<=q-len(blocked)-len(omitted)
                basecover = base.keys()|used|basepay|rowvc
                for cover in (spoke,basecover):
                    assert cover<=f|x and all(cover&s for s in tx.values())
                comp = set(des)|{native[v] for v in base.keys()-blocked}
                comp |= {word(u+base[v]) for u,v,e,i,mode in steps}
                comp |= rowpack|hp
                assert comp<=ts.keys()
                assert len(set().union(*(ts[t] for t in comp)))==3*len(comp)
                D, p, k, l = len(blocked)-len(des),len(steps),len(live),len(vc)
                assert len(comp)==q-D+p+len(rowpack)+len(hp)<=q
                assert len(spoke)<=2*q-D+k+2*p+l+len(hc)
                assert len(basecover)<=2*q-D-l+2*len(rowpack)-k
                assert len(spoke)+len(basecover)<=4*q+len(hc)-2*len(hp)
                mode = "".join(sorted(s[4] for s in steps)) or "-"
                changed = sum(s[4]!="P" and s[1] not in flex for s in steps)
                if name=="boundary":
                    assert mode=="D" and "Tb" in spoke and "TU" in used
                    assert "Tbc" in comp and "TUa" in comp
                if name.startswith("compete"):
                    assert len(steps)==1 and outgo=={"bc"} and ignored in {1,2}
                witnesses_seen.add((mode,changed,ignored))
                result[mode,changed,ignored,l,len(comp),len(spoke),len(basecover)] += 1
        return result

    result = visit(frozenset(),frozenset(),frozenset())
    assert result
    if name in {"packed-second","becomes-fixed"}:
        assert ("S",1,0) in witnesses_seen
    if name.startswith("compete"):
        assert len(terminal_des)==2
    print(name,"rank",q,"states",visit.cache_info().misses,"complete choices",sum(result.values()))
    for key,number in sorted(result.items()):
        print(" ",*key,"count",number)
    visit.cache_clear()

if __name__=="__main__":
    for name,data in fixture.items():
        solve(name,data)
