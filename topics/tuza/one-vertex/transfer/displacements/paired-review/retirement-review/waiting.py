"""Exact stale waiting-source fixture. Enumerate all designation orders and verify both endings."""
from collections import Counter
from itertools import permutations
from hypotheses import Graph,base,word,triangles,rank,only

assert __debug__
g=Graph(base)
soft,joint,dangerous=g.check(set(),True)
assert (soft,joint,dangerous)==({"as"},{"ad":{"s"}},set())
assert g.parent["as"]=="ae"
assert g.adj["as"]=={word("aRS")} and g.adj["ae"]=={word("aRS"),word("aRP")}
assert g.collisions=={word("aRS"):"Ta"}
assert not g.adj["fs"] and not g.adj["ad"]
assert g.native["fs"]==word("sfU")
assert all(g.labels[t[:2]]==1 for t in g.internal)

def parse_words(s):
    return {word(t) for t in s.split()}

regular=parse_words("nAC pBD sSM zPQ sKE lOF")
special=word("dUW")
assert g.contacts-g.oc==regular|{special}
active={g.base[u]+a for u,a in g.head.items()}
assert all(not g.ts[t]&active for t in regular|{special})
assert all(all(u in g.head for u in g.touch[t]) for t in regular)
assert g.touch[special]=={"ad","dy"}
# The only clean requests are aU from asS, dU from dsK and aT from aeR.
assert g.w=={("a","s","U"):{("e",word("RS"))},
             ("d","s","U"):{("l",word("KO"))},
             ("a","e","T"):{("z",word("RP"))}}
assert all(all(not (g.ts[t]&{z+a}) for t in regular) for a,b,z in g.w)
# Regular contacts are always eligible. As soon as dUW is chosen it forces
# the waiting step. No other possible designation blocks an idle receiver.
def history():
    for order in permutations(sorted(regular)):
        yield order
        for i in range(7):
            before=set(order[:i])
            blocked=set().union(*(g.touch[t] for t in before))
            assigned={t for t in g.internal if g.touch[t]&blocked}
            # Explicitly reconstruct the a-row. Possible contacts aRS and aRP
            # both have a permanently unlisted endpoint aeR.
            live=any(t[2]=="a" and g.touch[t]<=blocked for t in assigned)
            assert live==parse_words("nAC pBD").issubset(before)
            issued=word("aRS") in assigned
            restored=issued and word("aRP") not in assigned
            if restored and live:
                assert word("sSM") in before and word("zPQ") not in before
                entry=2 if word("dKO") in assigned else 1
                yield entry

counts=Counter(x if isinstance(x,int) else 0 for x in history())
assert counts==Counter({0:720,1:36,2:216})
print("orders without wait, one request, two requests",counts[0],counts[1],counts[2])

for wait in (False,True):
    des=regular|({special} if wait else set())
    blocked=set().union(*(g.touch[t] for t in des))
    # aeR now has both assignments, so asS keeps its own base. In either
    # ending the protected contact replaces the native of aeR.
    assert "ae" not in blocked
    assert all(g.touch[t]&blocked for t in g.adj["ae"])
    row_matching=parse_words("aAB uCD dKO vEF")
    assert all(g.touch[t]<=blocked for t in row_matching)
    dropped=parse_words("ae an ap az dl ds lv nu pu sv")
    enlarged=dropped|(parse_words("ad as") if wait else set())
    assert not triangles(dropped)
    assert set(triangles(enlarged))==({"ads"} if wait else set())
    # The two ordinary covers use the same outside payment on aT.
    spoke=(g.base.keys()-dropped)|parse_words("ax ux dx vx aA aB uC uD dK dO vE vF aP aR aS aT yX")
    spoke|={t[:2] for t in regular}
    spoke|=parse_words("UW") if wait else parse_words("dU yW")
    missed={t for t,e in g.tx.items() if not e&spoke}
    assert missed==({word("dsU")} if wait else set())
    choices=[None] if not wait else ["ds","ad","as"]
    for cover_edge in choices:
        bought=set()
        if cover_edge:
            bought.add(cover_edge if cover_edge in dropped else word("sU"))
        finished=spoke|bought
        assert finished<=g.f|g.x and len(finished)==32 and all(e&finished for e in g.tx.values())
    bc=g.base.keys()|parse_words("aA uC dK vE aR aT yX UW")|{t[:2] for t in regular}
    if not wait:
        bc.add(word("yW"))
    assert bc<=g.f and len(bc)==32-int(wait) and all(e&bc for e in g.tx.values())
    comp=des|row_matching|{word("aRS")}|{g.native[u] for u in g.base.keys()-blocked-{"ae"}}
    assert not any(g.ts[t]&enlarged for t in comp)
    if wait:
        comp.add("ads")
    assert len(comp)==17 and comp<=g.ts.keys() and len(set().union(*(g.ts[t] for t in comp)))==51
    print("waiting",wait,"spoke",len(finished),"base",len(bc),"comparison",len(comp))
