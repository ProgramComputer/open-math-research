"""Independent finite checks on Tuza's paired and common-request examples."""
from collections import defaultdict
from functools import cache
from itertools import combinations, product

assert __debug__

def add(*records):
    return tuple(" ".join(cols).strip() for cols in zip(*records))

ring = ("asA atB auC avD awE bsF btG buH bvI bwJ",
        "AB BC CD DE EA FG GH HI IJ JF", "AF BG CH DI EJ", "")
far = ("dfK dgL dhM diN djO efP egQ ehR eiS ejT",
       "KL LM MN NO OK PQ QR RS ST TP", "KP LQ MR NS OT", "")
square = ("dlK dgL dhM diN elO egP ehQ eiX",
          "KL LM MN NK OP PQ QX XO", "KO LP MQ NX", "")
pivot = ("akR alS klT dnS kyU nyW", "RS UW", "RU SW", "aT")
common = ("abR ahP bcS ckQ acT ghW gkV", "RP SQ WV", "RS PW QV", "")
extra = ("amB anD mnL", "BD", "BM DE", "aL mM")

paired = {
    "raw": ("abR acS bcT", "RS", "PR QS", "aT bP"),
    "two-special": ("asA atB bsF ctG stT bjH cjI", "AB FH GI", "AF BG HI", "aT"),
    "two-ordinary": add(ring, ("akR alS klT kyU lzW yjM zjN", "RS UM WN", "RU SW MN", "aT")),
    "sponsor": add(ring, ("akR alS klT", "RS", "RU SV", "aT kU")),
    "second-witness": add(ring, ("akR alS klT anV acT", "RS RV", "RU SW VY", "kU")),
    "convert": add(ring, square, pivot),
    "provisional": add(ring, square, pivot, ("afV mlV", "", "VY", "fY")),
    "one-displacement": add(square, pivot),
    "two-displacements": add(ring, ("fhK fjL fnM fiN frO ghP gjQ gnR giS grT", *far[1:]),
                             ("akU dsU kyW flV dhV lyX shZ", "UV WX", "UW VX", "dZ")),
    "path": add(ring, ("akU dsU kyW dhV hyX dlK esK ltM eqL qtN ejO fsO jnQ fiP inR",
                       "UV WX KL MN OP QR", "UW VX KM LN OQ PR", "")),
    "exterior": add(ring, far, ("acU cdV dsU afV", "UV", "", "")),
}
joint = {
    "unexposed": add(common, ("", "", "", "bT")),
    "exposed": add(common, ("", "", "TU", "bT")),
    "idle": add(common, ("ayU", "", "TU", "bT")),
    "extra-head": add(common, ("", "", "TU", "yT")),
}
mix = {"mix-"+n: add(data, extra) for n, data in joint.items() if n!="extra-head"}
mix["mix-head"] = add(
    ("abR bcP acV adS bdT ceW bfA cgB ahC ehD fyE gyF fzI gzJ",
     "RS PT VW AE EI BJ FJ CD", "ST AR BP CV DW EF IJ", ""),
    ("amG anH mnK", "GH", "GU HY", "aK mU"),
    ("avO awZ vuN urM auL swQ srX", "OZ NM QX", "ON ZQ MX", "vL"))
mix["mix-special"] = add(
    (common[0], common[1], "RS PX WY QV", "bT"),
    ("asA atB dsF etG stL djH ejI", "AB FH GI", "AF BG HI", "aL"),
    ("amU anC mnJ", "UC", "UM CN", "aJ mM"), ("ayO", "", "TO", ""))
limited = ("abR ahS acT chV bjT", "RS TV", "RP SQ TU", "bP")
bad = add(joint["idle"], ("yzJ", "UJ", "JF", ""))

def side(a,b):
    return "".join(sorted((a,b)))

def pairs(t):
    return frozenset(side(*e) for e in combinations(t,2))

def triangles(edges):
    vertices = sorted(set("".join(edges)))
    return {"".join(t): pairs(t) for t in combinations(vertices,3) if pairs(t) <= edges}

def rank(tris):
    # Branch on which triangle, if any, uses one multiply covered edge.
    # If a triangle has two private edges we can always take it, exchanging
    # at most one triangle on the remaining edge.
    face = list(tris.values())
    mask = defaultdict(int)
    for i,f in enumerate(face):
        for e in f:
            mask[e] |= 1 << i
    delete = [0 for f in face]
    for i,f in enumerate(face):
        for e in f:
            delete[i] |= mask[e]

    def indices(bits):
        while bits:
            choose = bits & -bits
            bits ^= choose
            yield choose.bit_length()-1

    @cache
    def visit(bits):
        if not bits:
            return 0
        for i in indices(bits):
            if sum((mask[e]&bits).bit_count()>1 for e in face[i]) <= 1:
                return 1 + visit(bits & ~delete[i])
        comp = todo = bits & -bits
        while todo:
            a = todo & -todo
            nbr = delete[a.bit_length()-1] & bits & ~comp
            todo = (todo ^ a) | nbr
            comp |= nbr
        if comp != bits:
            return visit(comp) + visit(bits ^ comp)
        chosen = max((v & bits for v in mask.values()), key=int.bit_count)
        take = max(1+visit(bits & ~delete[i]) for i in indices(chosen))
        return max(take, visit(bits ^ chosen))
    result = visit((1 << len(face))-1)
    visit.cache_clear()
    return result

def parse(case):
    ns, os, ms, es = (s.split() for s in case)
    assert len(set(ns))==len(ns)
    assert all(len(n)==3 and n[:2].islower() and n[2].isupper() for n in ns)
    h = {c for word in ns+os+ms+es for c in word if c.islower()}
    assert "x" not in h
    m = {side(*e) for e in ms}
    ends = set("".join(ms))
    assert all(e.isupper() for e in ms) and len(ends)==2*len(ms)
    bases = {}
    mates = {}
    native = set()
    for a,b,r in ns:
        assert len({a,b,r}) == 3 and not native & pairs(a+b+r)
        native.update(pairs(a+b+r))
        bases[side(a,b)] = r
        mates[a,r], mates[b,r] = b,a
    f = native | m | {side(*e) for e in os+es}
    x = {side("x",a) for a in h}
    assert {u for u in f if u.islower()} == bases.keys()
    return f,m,x,h,ends,bases,mates

def verify(name, case):
    f,m,x,h,ends,natives,owner = parse(case)
    q = len(natives)
    ranks = [rank(triangles(g)) for g in (f,f-m,(f-m)|x)]
    assert ranks == [q,q,q], (name, ranks)
    oc, mc = defaultdict(set), defaultdict(set)
    for t in triangles(f):
        if not set(t)&h:
            raise AssertionError("exterior triangle")
        if len(set(t)&h)==1:
            r,s,a = t
            table = mc if r+s in m else oc
            table[a,r].add(s)
            table[a,s].add(r)
    assert all(e in owner for e in oc)
    active = {e for e in oc if e[1] in ends and oc[e]&ends}
    for (a,r),b in owner.items():
        if r in ends:
            assert not (oc[a,r] and oc[b,r])
    bad_arrows = set()
    possible,unclean = defaultdict(set),defaultdict(set)
    for (a,r),b in owner.items():
        for s in oc[a,r]:
            for (c,p),d in owner.items():
                if c!=a and d==b and side(a,c) in natives:
                    z = natives[side(a,c)]
                    if any(side(p,k)!=side(r,s) for k in oc[c,p]):
                        if z not in ends or any(side(i,z) in f for i in h-{a,c}):
                            bad_arrows.add(side(a,c))
            if {r,s} <= ends:
                y = owner[a,s]
                for z in set("".join(f))-h-{r}:
                    if side(a,z) in f and side(b,z) in f:
                        assert z!=s
                        if owner.get((b,z))==y:
                            unclean[a,b,z].add((y,side(r,s)))
                        else:
                            assert (a,z) in owner
                            possible[a,b,z].add((y,side(r,s)))
    collision = {(a,label,z) for (a,b,z),ys in unclean.items() for y,label in ys}
    allows = {(a,z) for a,b,z in possible}
    dual = set()
    hard_common = set()
    unprotected = set()
    for (a,z),c in owner.items():
        if z not in ends and oc[a,z] and oc[c,z]:
            assert len(oc[a,z]|oc[c,z])==1
        for b in h:
            A = possible.get((a,b,z))
            if not A:
                continue
            for v in oc[c,z]:
                if z in ends and v not in ends:
                    continue
                d = owner[c,v]
                assert b!=d and any(y!=d for y,r in A)
                if z not in ends:
                    assert all(y!=d for y,r in unclean[a,b,z])
                assert owner.get((d,z))==b and v not in ends
            for d in h:
                C = possible.get((c,d,z),set())
                if not any(r!=s for (_,r),(_,s) in product(A,C)):
                    continue
                if b!=d:
                    assert any(r!=s and len({b,d,y,j})==4 for (y,r),(j,s) in product(A,C))
                    raise AssertionError("two opposite sources with distinct incoming heads")
                dual.add((side(a,c),z))
                assert (b,z) not in owner and not oc[a,z] and not oc[c,z]
                for v in mc[a,z]:
                    if (a,v) not in active:
                        hard_common.add((a,z,v))
                        y = owner.get((a,v))
                        if not y or (y,v) in active or {(a,v),(y,v)}&allows:
                            unprotected.add((a,z,v))
    if name in paired:
        assert not bad_arrows and not dual and not unprotected
        assert len(collision)==int(name not in {"path","exterior"})
    else:
        assert bad_arrows==({"au"} if name=="mix-head" else {"ac"})
        assert len(dual)==int(name not in {"limited","extra-head"})
        assert len(collision)==int(name in mix)+int(name=="mix-special")
        assert bool(unprotected)==(name=="boundary")
        assert bool(hard_common)==(name in {"idle","mix-idle","mix-special","boundary"})
    print(f"{name:18} {q:2} {len(collision):2} {len(dual):2} {len(hard_common):2} {len(unprotected):2}")

if __name__=="__main__":
    print("case                q  P  J  C  B")
    for name,case in (paired | joint | mix | {"limited":limited, "boundary":bad}).items():
        verify(name,case)
