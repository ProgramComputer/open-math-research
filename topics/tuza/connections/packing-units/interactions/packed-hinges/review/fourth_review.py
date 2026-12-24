"""Illustrate why a clique owner's packed fourth edge counts as live."""
from itertools import combinations


def edges(word):
    return {a + b for a, b in combinations(sorted(word), 2)}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    packing = ("azb", "axc", "bcd")
    support = set.union(*(edges(t) for t in packing))
    red = set("xz bx cz be ce de".split())
    assert len(support) == 9 and red.isdisjoint(support)
    graph = red | support
    faces = {t: edges(t) for t in map("".join, combinations("abcdexz", 3)) if edges(t) <= graph}
    assert len(faces) == 14
    for u in combinations(faces.values(), 4):
        assert len(set.union(*u)) < 12
    pages = sorted(t for t, e in faces.items() if len(e & support) == 1)
    assert pages == ["bce", "bde", "bxz", "cde", "cxz"]
    # Ordinary bases and a fixed pair of opposite edges of the private clique.
    fixed = {"bz", "cx", "bd", "ce"}

    def missed(pair):
        return sorted(t for t, e in faces.items() if not e & (fixed | pair))

    assert "abc" in missed({"az", "ax"})
    assert not missed({"az", "ab"}) and not missed({"ax", "ac"})
    print("triangles", len(faces), "maximum packing", len(packing))
    print("pages", *pages)
    print("missed with the central pair", *missed({"az", "ax"}))
    print("either side covers all triangles")
    print("PASS")
