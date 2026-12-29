"""Exact finite checks for the global-cut proof. Use Python 3.10 or newer."""

from collections import Counter
from functools import cache
from itertools import combinations, product


def key(vertices):
    """Canonical undirected edge or triangle on single-character vertices."""
    return "".join(sorted(vertices))


def edges(triangle):
    return {key(pair) for pair in combinations(triangle, 2)}


def faces(graph):
    return [key(t) for t in combinations(sorted(set("".join(graph))), 3)
            if edges(t) <= graph]


def rank(triangles):
    """Delete one triangle or take it and delete all its conflicts."""
    masks = [sum(1 << i for i, u in enumerate(triangles)
                 if edges(t) & edges(u)) for t in triangles]

    @cache
    def best(mask):
        if not mask:
            return 0
        bit = mask & -mask
        j = bit.bit_length() - 1
        return max(best(mask ^ bit), 1 + best(mask & ~masks[j]))

    return best((1 << len(triangles)) - 1)


def subsets(items, size=None):
    sizes = range(len(items) + 1) if size is None else [size]
    for k in sizes:
        yield from combinations(items, k)


def lift(family, tip, contacts, exposed, counts):
    """The paths here are single arcs. Record the triangle for each payment."""
    chosen = dict(family)
    pack = []
    if len(exposed) == 2 and chosen.get("RS") in ("ab", "ah", "dc", "de"):
        hit = chosen.pop("RS")
        pack.append("abh" if hit[0] == "a" else "dce")
        # Only ah can also be reached from another source in this family.
        if hit == "ab" and "ah" in chosen.values():
            pack.append("aRS")
            chosen = {u: v for u, v in chosen.items() if v != "ah"}
            counts["paired"] += 1
    for source, sink in chosen.items():
        if sink.startswith("*"):
            pack.append(source + ("c" if source == "RU" else "h"))
        elif len(sink) == 1:
            pack.append(sink + source)
        elif tip[sink] not in exposed:
            pack.append(sink + tip[sink])
        else:
            # The last case is a good base pointing directly to ah.
            assert sink == "ah" and source in ("ap", "aq")
            if "ST" in chosen:
                assert "h" in contacts["ST"]
                counts["blocked"] += 1
                pack.append(source + "S")
            else:
                pack.append("ahS")
    assert len(pack) == len(family)
    return pack


def purchase(cut, tip, good):
    """Translate a vertex cut and the owner budget into actual graph edges."""
    bought = set()
    for u in cut:
        if u.startswith("*"):
            bought.add(u[1:])
        elif len(u) == 1:
            bought.add(key(u + "x"))
        elif u in tip and u not in good:
            bought.add(key(u[0] + tip[u]))
        else:
            bought.add(key(u))
    for base, place in tip.items():
        use_leg = base in good and base[0] in cut
        bought.add(key(base[0] + place if use_leg else base))
    return bought


def check_network(arcs, tip, good, contacts, exposed, old, large, counts):
    # There are no internal vertices. A path family is a matching of arcs.
    counts["networks"] += 1
    largest = 0
    for family in subsets(arcs):
        size = len(family)
        if len(set().union(*family)) != 2 * size:
            continue
        counts["families"] += 1
        largest = max(largest, size)
        pack = lift(family, tip, contacts, exposed, counts)
        assert all(key(t) in old for t in pack)
        assert len(set().union(*map(edges, pack))) == 3 * size
    assert largest <= len(tip)

    # Disjoint paths give the lower bound. Verify all cuts at that bound.
    vertices = sorted(set().union(*arcs))
    found = False
    for cut in subsets(vertices, largest):
        if not all(set(arc).intersection(cut) for arc in arcs):
            continue
        counts["cuts"] += 1
        found = True
        bought = purchase(cut, tip, good)
        assert bought <= set().union(*map(edges, large))
        assert len(bought) <= len(tip) + largest
        assert all(bought & edges(t) for t in large)
    assert found


def check_instance(second_pair, at_r, at_s, counts):
    owners = "abR ahS bhV apP aqQ pqS dcR deS".split()
    if second_pair:
        owners.append("ceW")
    tip = {t[:2]: t[2] for t in owners}
    q = len(owners)
    packed = set().union(*map(edges, owners))
    assert len(tip) == q and len(packed) == 3 * q
    graph = packed | {"RS", "PQ", key("aV")}
    if second_pair:
        graph.add(key("dW"))
    contacts = {label: hs for label, hs in [("RU", at_r), ("ST", at_s)] if hs}
    for label, heads in contacts.items():
        for head in heads:
            graph |= edges(label + head)
    matching = set(contacts)
    assert packed.isdisjoint(matching)
    heads = set("abchdepq")
    spokes = {key(h + "x") for h in heads}
    old = faces(graph)
    small = faces(graph - matching)
    augmented = faces((graph - matching) | spokes)
    large = faces(graph | spokes)
    assert rank(old) == rank(small) == rank(augmented) == q
    counts["graphs"] += 1

    # Recover the contacts, alternates and statuses from the underlying graph.
    ordinary = {"aPQ", "aRS", "dRS"}
    expected = ordinary | {l + h for l, hs in contacts.items() for h in hs}
    assert {t for t in old if len(set(t) & heads) == 1} == set(map(key, expected))
    assert "ad" not in graph
    row_bases = [z for z in tip if z[0] in "ad"]
    alt = {(z, t) for z in row_bases for t in set("".join(graph)) - heads
           if t != tip[z] and key(z + t) in old}
    allowed = {("ab", "V"), ("ah", "V"), ("ap", "S"), ("aq", "S")}
    if second_pair:
        allowed |= {("dc", "W"), ("de", "W")}
    assert alt == allowed
    forbidden = {z for z, t in alt if key(z[0] + t) not in packed}
    assert all(any(key(z[0] + tip[z]) in edges(t) for t in ordinary)
               for z in row_bases)
    good = set(row_bases) - forbidden
    assert good == ({"ap", "aq"} if second_pair else {"ap", "aq", "dc", "de"})

    # A designated column contact takes precedence over every other contact.
    arcs = [("PQ", "a"), ("ap", "ah"), ("aq", "ah")]
    exposed = set()  # Only track the two shared tips R and S.
    for label, rows in contacts.items():
        if set(rows) & set("ch"):
            exposed.add(label[0])
            arcs.append((label, "*" + label))
            continue
        for row in rows:
            base, = [z for z in row_bases if z[0] == row and tip[z] == label[0]]
            arcs.append((label, row if base in good else base))

    # Check every tie permitted by the priority for unexposed tips.
    def targets(pair):
        return [z for z in pair if tip[z] not in exposed] or list(pair)

    first = targets(("ab", "ah"))
    second = targets(("dc", "de")) if second_pair else ["d"]
    for u, v in product(first, second):
        network = arcs + [("RS", u), ("RS", v)]
        check_network(network, tip, good, contacts, exposed, old, large, counts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for flag in (False, True):
        counts = Counter()
        for r, s in product(("", "a", "d", "c", "ac", "ad"),
                            ("", "a", "d", "h", "dh", "ad")):
            check_instance(flag, r, s, counts)
        print("rank", 8 + int(flag), *[f"{k}={counts[k]}" for k in sorted(counts)])
