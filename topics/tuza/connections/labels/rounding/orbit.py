"""Check the six-owner orbit and the edge lists for each exchange, Python 3.10+."""
from collections import Counter
from itertools import combinations, permutations, product


OWNERS = dict(zip("ABCDEF", ("015", "024", "036", "123", "147", "567")))
EDGES = {"".join(e): k for k, t in OWNERS.items() for e in combinations(t, 2)}
VERTICES = "01234567"
FLIP = str.maketrans("013467", "104376")


def edges(t):
    return {"".join(e) for e in combinations(sorted(t), 2)}


def columns(p):
    # A vertex is named by the sorted set of owners containing it.
    # The sorted list keeps multiplicities and forgets vertex names.
    return tuple(sorted(tuple(i for i, k in enumerate(p) if v in OWNERS[k])
                        for v in VERTICES))


def check_exchange(used, demands, pages, groups, missing):
    available = {e for e in EDGES if EDGES[e] in used}
    needed = [e for t in demands for e in edges(t)] + list(pages)
    assert len(demands) + len(pages) == len(used) + 1
    assert len(needed) == len(set(needed)) and set(needed) <= available
    expected = {v: "".join(sorted(EDGES[e] for e in pages if v in e))
                for v in set("".join(pages))}
    assert groups == expected
    assert (edges(groups) - EDGES.keys()) == set(missing)


def residual():
    triangles = [edges(t) for t in combinations(VERTICES, 3)
                 if edges(t) <= EDGES.keys() and "".join(t) not in OWNERS.values()]

    def cost(rows):
        if not rows:
            return 0
        return 1 + min(cost([t for t in rows if e not in t]) for e in rows[0])

    dist = Counter()
    for prescriptions in product(*(edges(t) for t in OWNERS.values())):
        dist[cost([t for t in triangles if t.isdisjoint(prescriptions)])] += 1
    assert dist[4] > 0 and max(dist) == 4
    print("Cost counts over all prescriptions:", sorted(dist.items()))


def main():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    assert len(EDGES) == 18
    assert {"".join(sorted(t.translate(FLIP))) for t in OWNERS.values()} == set(OWNERS.values())
    orbit = Counter(columns(p) for p in permutations(OWNERS))
    print("Owner permutations:", sum(orbit.values()))
    print("Distinct incidence systems:", len(orbit))
    print("Multiplicity distribution:", sorted(Counter(orbit.values()).items()))
    assert len(orbit) == 360 and set(orbit.values()) == {2}
    residual()
    check_exchange("ABCDEF", ("056", "124", "157"), ("01", "02", "03", "13"),
                   {"0": "ABC", "1": "AD", "2": "B", "3": "CD"}, ())
    check_exchange("ABCDEF", ("023", "056", "157"), ("01", "04", "12", "14"),
                   {"0": "AB", "1": "ADE", "2": "D", "4": "BE"}, ())
    check_exchange("ACF", ("056",), ("01", "36", "67"),
                   {"0": "A", "1": "A", "3": "C", "6": "CF", "7": "F"},
                   ("07", "16", "37"))
    check_exchange("AEF", ("157",), ("01", "47", "67"),
                   {"0": "A", "1": "A", "4": "E", "6": "F", "7": "EF"},
                   ("07", "16", "46"))
    check_exchange("ACEF", ("056", "157"), ("01", "03", "14"),
                   {"0": "AC", "1": "AE", "3": "C", "4": "E"}, ("34",))
    print("Checked five exchanges for owner edges and endpoint groups.")


if __name__ == "__main__":
    main()
