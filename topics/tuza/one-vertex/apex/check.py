"""Check the local alternatives in Lemma 3 and the explicit exchanges in Lemmas 4-5.

Uses only the Python 3 standard library. Run with assertions enabled.
Lowercase except x = head, uppercase = exterior, x = apex.
"""

from itertools import combinations
from functools import lru_cache


def edges(triple):
    return tuple(combinations(sorted(triple), 2))


def pack_edges(packing):
    return {edge for t in packing for edge in edges(t)}


def visible(packing, outside):
    heads = {a for t in packing for a in t if a.islower()}
    return pack_edges(packing) | set(outside) | {tuple(sorted(("x", a))) for a in heads}


def choices(seen, n):
    """Partition into distinct existing names or fresh names in order of introduction."""
    if n == 0:
        yield ""
        return
    for a in sorted(seen) + [chr(ord("a") + len(seen))]:
        for rest in choices(seen | {a}, n - 1):
            yield a + rest


def profiles(pattern, owners=("abR",), outside=(), contacts=()):
    if not pattern:
        yield owners, outside, contacts
        return
    # First two contacts at aR. Last contact at its mate bR.
    u = "b" if len(pattern) == 1 else "a"
    heads = {v for t in owners for v in t if v.islower()}
    colors = {v for t in owners for v in t if v.isupper()}
    mode = pattern[0]
    for labels in choices(heads, 1 if mode == "E" else 3):
        if len(set(u + labels)) != len(u + labels):
            continue
        other = sorted(colors - {"R"}) + [chr(ord("R") + len(colors))]
        for s in other if mode == "E" else ["R"]:
            if mode == "E":
                contact = u + s
                fresh = (u + labels + s,)
                exterior = tuple(sorted(set(outside) | {("R", s)}))
            else:
                # labels d,c,f gives unit udf and partner dcR.
                d, c, f = labels
                contact = u + d
                fresh = (u + d + f, d + c + "R")
                exterior = outside
            if contact in contacts:
                continue
            new = list(owners)
            for t in fresh:
                if all(set(old) != set(t) for old in new):
                    new.append(t)
            if len(pack_edges(new)) == 3 * len(new):
                yield from profiles(pattern[1:], tuple(new), exterior, contacts + (contact,))


def augment(owners, outside):
    """Find a gain of one on visible edges, or exhaust both branches at each triangle."""
    graph = visible(owners, outside)
    vertices = sorted({v for edge in graph for v in edge})
    triangles = tuple("".join(t) for t in combinations(vertices, 3) if set(edges(t)) <= graph)
    compatible = [sum(1 << j for j, other in enumerate(triangles)
                      if len(set(t) & set(other)) < 2) for t in triangles]

    @lru_cache(None)
    def branch(mask, needed):
        if needed == 0:
            return ()
        if mask.bit_count() < needed:
            return None
        i = (mask & -mask).bit_length() - 1
        rest = branch(mask & compatible[i], needed - 1)
        if rest is not None:
            return (triangles[i],) + rest
        return branch(mask ^ (1 << i), needed)

    result = branch((1 << len(triangles)) - 1, len(owners) + 1)
    if result is not None:
        validate(owners, graph, result)
        return True
    return False


def validate(owners, graph, replacement):
    assert len(pack_edges(owners)) == 3 * len(owners)
    assert len(replacement) == len(owners) + 1
    assert len(pack_edges(replacement)) == 3 * len(replacement)
    assert pack_edges(replacement) <= graph


def local_rule(pattern, owners, contacts):
    packed = {frozenset(t) for t in owners}

    def has(*triangles):
        return all(frozenset(t) in packed for t in triangles)

    if pattern.startswith("EE"):
        # acS and adT are forced by first occurrence order.
        assert has("acS", "adT") and contacts[:2] == ("aS", "aT")
        assert pattern[2] == "P" and has("bcd")
        assert contacts[2] in ("bc", "bd")
    elif pattern.startswith("EP"):
        d = contacts[1][1]
        c, = next(set(t) - {d, "R"} for t in owners if {d, "R"} <= set(t))
        f, = next(set(t) - {"a", d} for t in owners if {"a", d} <= set(t))
        assert has("a" + d + f, d + c + "R")
        if pattern[2] == "E":
            assert contacts[2] == "bS"
            assert has("b" + d + "S") or has("a" + c + "S", "b" + f + "S")
        else:
            assert contacts[2] == "b" + c
            assert has("a" + c + "S", "b" + c + f)
    else:
        assert pattern.startswith("PP")
        assert has("a" + contacts[0][1] + contacts[1][1])


def main():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    expected = {"EEE": (7, 0), "EEP": (13, 2), "EPE": (16, 3),
                "EPP": (42, 1), "PPE": (34, 2), "PPP": (166, 8)}
    for pattern, counts in expected.items():
        total = survivors = 0
        for owners, outside, contacts in profiles(pattern):
            total += 1
            if not augment(owners, outside):
                survivors += 1
                local_rule(pattern, owners, contacts)
        print(pattern, total, survivors)
        assert (total, survivors) == counts
    rows = [
        ("abR dcR fgR adf agS bdS", "RS", "xab xcd xfg RSb Rag Rdf Sad"),
        ("abR dcR fgR adf acS bcf", "RS", "xab xcd xfg RSa Rbc Rdf acf"),
        ("zaA zbB zcC adB ceB abc", "AB BC", "xad xbz xce ABa BCz Bbc acz"),
    ]
    for old, exterior, new in rows:
        owners = old.split()
        validate(owners, visible(owners, [tuple(e) for e in exterior.split()]), new.split())
    print("PASS. 278 profiles, 16 survivors, 3 further exchanges.")


if __name__ == "__main__":
    main()
