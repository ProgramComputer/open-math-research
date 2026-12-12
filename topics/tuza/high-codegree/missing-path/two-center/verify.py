"""Replay the 1,488 literal reductions with only Python's standard library."""
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations, permutations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
POSITIONS = tuple(range(5))
PAIRS = tuple(combinations(POSITIONS, 2))
STAGES = {"mixed": 1460, "partial-core": 4, "reserved-rim": 11, "direct": 13}
SOURCE_DIGEST = "ef0907866135cbc6b6fa8fc5b67c64cd5d5535af6ca3271d870b0996ad47250a"


def private_actions():
    for perm in permutations(POSITIONS):
        vertex_image = [
            sum(1 << perm[i] for i in POSITIONS if mask >> i & 1)
            for mask in range(32)
        ]
        edge_image = [1 << PAIRS.index(tuple(sorted((perm[a], perm[b]))))
                      for a, b in PAIRS]
        yield vertex_image, edge_image


ACTIONS = tuple(private_actions())


@cache
def canonical_private(site):
    private, *parents = site
    assert 0 <= private < 1024 and all(0 <= q < 32 for q in parents)
    used_edges = [j for j in range(10) if private >> j & 1]
    return min((sum(edge[j] for j in used_edges), *(vertex[q] for q in parents))
               for vertex, edge in ACTIONS)


def canonical_pair(pair):
    left, right = pair
    def reverse(site):
        return (site[0], *reversed(site[1:]))
    return min(tuple(sorted((canonical_private(a), canonical_private(b))))
               for a, b in ((left, right), (reverse(left), reverse(right))))


def graph(pair):
    core = set(combinations(range(7), 2)) - {(2, 3), (3, 4), (4, 5), (5, 6)}
    edges = set(core)
    for center, (d, *contacts) in enumerate(pair):
        offset = 7 + 5 * center
        real = set()
        for j, (a, b) in enumerate(PAIRS):
            if d >> j & 1:
                edges.add((offset+a, offset+b))
                real.update((offset+a, offset+b))
        for tip, mask in enumerate(contacts, 2):
            for p in POSITIONS:
                if mask >> p & 1:
                    real.add(offset+p)
                    edges.add((tip, offset+p))
        edges.update((center, v) for v in real)
    return edges


def check_certificate(pair, cert):
    known = graph(pair)
    neighbors = [set() for _ in range(17)]
    for a, b in known:
        neighbors[a].add(b)
        neighbors[b].add(a)
    assert max(map(len, neighbors)) <= 11
    common = {e: neighbors[e[0]] & neighbors[e[1]] for e in known}
    assert all(len(v) <= 5 for v in common.values())
    assert common[(0, 1)] == set(range(2, 7))

    marked = {tuple(e) for e in cert["mark"]}
    selected = {tuple(e) for e in cert["cover"]}
    assert len(marked) == len(cert["mark"]) and marked and marked <= known
    assert len(selected) == len(cert["cover"]) and selected <= known
    packed = cert["packing"]
    assert packed and len(selected) <= 2 * len(packed)
    spent = set()
    matched_tip_spokes = set()
    mixed = 0
    for t in packed:
        assert len(t) == 3 and t == sorted(set(t))
        a, b, c = t
        edges = set(combinations(t, 2))
        assert edges <= known and not spent & edges
        spent.update(edges)
        if a in (0, 1) and 2 <= b <= 6 < c:
            matched_tip_spokes.add((a, b))
        if 2 <= a < b <= 6 < c and cert["family"] != "direct":
            assert edges <= selected
            mixed += 1
    assert spent <= selected | marked

    # Every ambient triangle on a center edge occurs in its specified link.
    # A noncenter mark requires five actual common neighbors in the known graph.
    saturated = 0
    for a, b in marked:
        if a > 1:
            assert len(common[(a, b)]) == 5
            saturated += 1
        for v in common[(a, b)]:
            assert set(combinations(sorted((a, b, v)), 2)) & selected

    unhit_core = []
    for t in combinations(range(7), 3):
        e = set(combinations(t, 2))
        if e <= known and e.isdisjoint(selected):
            unhit_core.append(e)
    if cert["family"] in ("partial-core", "reserved-rim"):
        assert matched_tip_spokes <= marked
        for es in unhit_core:
            assert es.isdisjoint(marked | matched_tip_spokes)
    if cert["family"] == "mixed":
        assert not unhit_core and mixed in (1, 2)
    if cert["family"] != "direct":
        assert not saturated
    else:
        assert marked == spent - selected

    return {
        "certificates": 1,
        "packed_triangles": len(packed),
        "mixed_triangles_in_template": mixed,
        "unhit_core_triangles": len(unhit_core),
        "matched_tip_spokes": len(matched_tip_spokes),
        "noncenter_saturated_marks": saturated,
        "deficit": len(selected) - 2*len(packed),
    }


def main():
    if not __debug__:
        raise RuntimeError("Run the verifier with Python assertions enabled")
    file = HERE / "pairs.json"
    assert sha256(file.read_bytes()).hexdigest() == SOURCE_DIGEST
    pairs = [tuple(map(tuple, p)) for p in json.loads(file.read_text())]
    assert len(pairs) == 1587 and pairs == sorted(set(pairs))
    assert all(len(p) == 2 and all(len(s) == 6 for s in p) for p in pairs)
    assert all(p == canonical_pair(p) for p in pairs)

    certfile = HERE / "certificates.jsonl"
    totals = defaultdict(Counter)
    seen = set()
    for line in certfile.read_text().splitlines():
        c = json.loads(line)
        i, stage = c["id"], c["family"]
        assert type(i) is int and 0 <= i < len(pairs) and i not in seen
        assert stage in STAGES
        seen.add(i)
        totals[stage].update(check_certificate(pairs[i], c))
    assert {stage: counts["certificates"] for stage, counts in totals.items()} == STAGES
    print(json.dumps({
        "source_domain": len(pairs),
        "certified_ids": len(seen),
        "remaining_ids": sorted(set(range(len(pairs))) - seen),
        "families": dict(sorted(totals.items())),
        "certificates_sha256": sha256(certfile.read_bytes()).hexdigest(),
    }, indent=2))


if __name__ == "__main__":
    main()
