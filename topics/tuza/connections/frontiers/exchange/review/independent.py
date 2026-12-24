"""Exhaustive independent checks. Run with Python 3.10+ and assertions enabled."""

from functools import cache
from itertools import combinations


def atoms(x):
    return [1 << i for i in range(x.bit_length()) if x & (1 << i)]


def subsets(x):
    """Subsets in order of increasing size."""
    entries = atoms(x)
    for size in range(len(entries) + 1):
        for block in combinations(entries, size):
            yield sum(block)


def allows(family, x):
    return not any(s & x == s for s in family)


def minimal(sets):
    result = []
    for x in sorted(sets, key=int.bit_count):
        if allows(result, x):
            result.append(x)
    return tuple(result)


def depths(family, domain):
    """Longest legal walk from 0, growing the union one set at a time."""
    distance = {0: 0}
    for current in domain:
        if current in distance:
            for member in family:
                nxt = current | member
                if nxt != current:
                    distance[nxt] = max(distance.get(nxt, 0), 1 + distance[current])
    # A longest walk inside X ends at the union of all members inside X.
    return {x: distance[union(f for f in family if f & x == f)] for x in domain}


def union(sets):
    result = 0
    for x in sets:
        result |= x
    return result


def obstructions(P, C, domain):
    """All possible unions of disjoint admissible sets give the feasible subsets."""
    first = [x for x in domain if allows(P, x)]
    second = [x for x in domain if allows(C, x)]
    good = {x | y for x in first for y in second if not x & y}
    bad = minimal(set(domain) - good)
    for d in bad:
        witnesses = {s & t for s in P for t in C if (s | t) & d == s | t}
        assert set(atoms(d)) <= witnesses
    return bad


def four():
    domain = tuple(subsets(15))
    families = []
    for size in range(16):
        for f in combinations(domain[1:], size):
            if all((a & b) not in (a, b) for a, b in combinations(f, 2)):
                families.append(f)
    lengths = {p: depths(p, domain) for p in families}
    impossible = certified = count = 0
    for p in families:
        for c in families:
            bad = obstructions(p, c, domain)
            count += len(bad)
            impossible += bool(bad)
            violations = {x for x in domain
                          if lengths[p][x] + lengths[c][x] > x.bit_count()}
            assert set(bad) <= violations
            certified += not violations
    remaining = len(families) ** 2 - impossible - certified
    data = len(families), len(families) ** 2, certified, impossible, remaining, count
    assert data == (167, 27889, 9220, 7246, 11423, 9484)
    print("Families, ordered pairs, certified, infeasible, other feasible, minimal failures", data)
    independent_matchings(domain, families, lengths)


def link_types(edges=()):
    """Label edges by insertion order and introduce new vertices consecutively."""
    if len(edges) == 4:
        yield tuple(s for s in subsets(15)
                    if len(set().union(*(edges[i] for i in range(4) if s >> i & 1)))
                    == 2 * s.bit_count())
        return
    n = len(set().union(*edges))
    for i in range(n + 1):
        for j in range(i + 1, n + 1 + int(i == n)):
            if (i, j) not in edges:
                yield from link_types(edges + ((i, j),))


def independent_matchings(domain, families, lengths):
    """Check the stronger abstract lemma separately, allowing matroid loops."""
    links = set(link_types())
    matroids = 0
    applicable = 0
    for circuits in families:
        independent = {x for x in domain if allows(circuits, x)}
        if any(not any((x | z) in independent for z in atoms(y & ~x))
               for x in independent for y in independent if x.bit_count() < y.bit_count()):
            continue
        matroids += 1
        rank = {x: max(y.bit_count() for y in subsets(x) if y in independent)
                for x in domain}
        for c in families:
            if any(d and 2 * rank[x] < x.bit_count() + d for x, d in lengths[c].items()):
                continue
            for link in links:
                applicable += 1
                best = max(x.bit_count() for x in link if x in independent)
                assert any(allows(c, sum(z for z in atoms(15 ^ x) if (x | z) in link))
                           for x in link if x in independent and x.bit_count() == best)
    assert (len(links), matroids, applicable) == (60, 68, 64620)
    print("Four-edge matching patterns, matroids, applicable triples", len(links), matroids, applicable)

    # Why the alternative proof needs a matroid. Two disjoint two-edge stars
    # are forbidden. An independent matching under the proposed nonmatroid
    # nullity cannot meet both stars, even though the numerical bound holds.
    stars = (3, 12)
    b = {x: int(all(x & s for s in stars)) for x in domain}
    d = lengths[stars]
    assert all(d[x] <= x.bit_count() - 2 * b[x] for x in domain if d[x])
    assert b[5] + b[6] > b[7] + b[4]
    for x in domain:
        if allows(stars, x) and b[x] == 0:
            assert any(x & s == 0 for s in stars)


def numerical():
    # Rebuild the five parts via a map to the vertices of a cycle.
    edges = [(i, j) for i, j in combinations(range(9), 2)
             if j // 2 - i // 2 in (1, 4) and (i, j) not in {(3, 4), (3, 5)}]
    assert len(edges) == 14
    labels = {e: 1 << i for i, e in enumerate(edges)}
    full = sum(labels.values())
    domain = tuple(subsets(full))
    matchings = [x for x in domain if 2 * x.bit_count() == len(
        {v for e in edges if x & labels[e] for v in e})]
    a = {x: max(y.bit_count() for y in matchings if y & x == y) for x in domain}
    b = {x: m // 2 for x, m in a.items()}
    p = minimal(x for x in domain if b[x])
    c = minimal(x for x in domain if a[x] != x.bit_count())
    assert all((z in p) == (not set(i) & set(j)) and (z in c) == bool(set(i) & set(j))
               for i, j in combinations(edges, 2) for z in [labels[i] | labels[j]])
    dp, dc = depths(p, domain), depths(c, domain)
    bad = [x for x in domain if dp[x] + dc[x] > x.bit_count()]
    assert not any(allows(p, full ^ y) and allows(c, y) for y in domain)
    square = sum(labels[i, j] for i in (0, 1) for j in (2, 3))
    assert obstructions(p, c, tuple(subsets(square))) == (square,)
    assert (dp[square], dc[square], a[square], b[square]) == (2, 3, 2, 1)
    data = len(p), len(c), dp[full], dc[full], bad[0].bit_count()
    assert data == (60, 31, 13, 13, 4)
    print("Rim family sizes, lengths, first failing size", data)


def pair_obstructions():
    """All minimal three-tip obstructions restricted to partial transversals."""
    pairs = (3, 12, 48)
    domain = tuple(subsets(63))
    allowable = [x for x in domain if allows(pairs, x)]
    triples = [x for x in allowable if x.bit_count() == 3]
    crosses = [x for x in allowable if x.bit_count() == 2]
    lengths = []
    for mask in range(1 << len(crosses)):
        forbidden = [z for i, z in enumerate(crosses) if mask >> i & 1]
        # Every two tips must have a permissible joint choice.
        if any(all((x | y) in forbidden for x in atoms(a) for y in atoms(b))
               for a, b in combinations(pairs, 2)):
            continue
        # All triples must fail. This forces the remaining minimal exclusions.
        c = forbidden + [z for z in triples if allows(forbidden, z)]
        assert obstructions(pairs, c, domain) == (63,)
        lengths.append(depths(c, domain)[63])
    assert len(lengths) == 15 ** 3 and min(lengths) >= 4
    print("Abstract three-tip cases, minimum and maximum cover lengths",
          len(lengths), min(lengths), max(lengths))


def general_pieces(full, triangles, optimal):
    """All five-vertex edge splits with a triangle in the first piece."""
    cases = joins = minimal_count = 0
    for g in subsets(full):
        present = [z for z in triangles if z & g == z]
        for h in subsets(g):
            f = g ^ h
            if not f or not optimal(h)[1]:
                continue
            k = len(optimal(h)[1])
            boundary = union(z & h for z in present if z & f)
            domain = tuple(subsets(boundary))
            covers = {x: x | optimal(h ^ x)[0] for x in domain}
            packs = {x: optimal(h ^ x)[1] for x in domain}
            for need in range((covers[0].bit_count() + 1) // 2, k + 1):
                cases += 1
                p = minimal(x for x in domain if len(packs[x]) < need)
                c = minimal(x for x in domain if covers[x].bit_count() > 2 * need)
                dp, dc = depths(p, domain), depths(c, domain)
                for x in obstructions(p, c, domain):
                    minimal_count += 1
                    loss = need - len(packs[x])
                    cost = covers[x].bit_count() - 2 * need
                    rhs = 1 + loss + 2 * len(packs[x]) - optimal(h ^ x)[0].bit_count()
                    assert dp[x] + dc[x] - loss - cost >= rhs >= 2
                for i in domain:
                    j = boundary ^ i
                    if not allows(p, i) or not allows(c, j):
                        continue
                    joins += 1
                    assert (f | i) != g
                    cover, packing = optimal(f | i)
                    packing += packs[i][:need]
                    cover |= covers[j]
                    assert union(packing).bit_count() == 3 * len(packing)
                    assert all(z & cover for z in present)
                    assert cover.bit_count() <= 2 * len(packing)
    assert (cases, joins, minimal_count) == (16025, 17520, 9860)
    print("Five-vertex general pieces by budget, joins, minimal failures",
          cases, joins, minimal_count)


def graph_checks(n):
    edge = {pair: 1 << j for j, pair in enumerate(combinations(range(n), 2))}
    triangles = tuple(sum(edge[pair] for pair in combinations(v, 2))
                      for v in combinations(range(n), 3))
    full = sum(edge.values())

    # Enumerate packings once in K_n. The largest support contained in each
    # graph gives a witness. Find a minimum cover by trying all small deletions.
    packings = {0: ()}
    for z in triangles:
        packings.update({u | z: items + (z,) for u, items in packings.items() if not u & z})
    supports = sorted(packings, key=int.bit_count, reverse=True)

    @cache
    def optimal(g):
        present = [z for z in triangles if z & g == z]
        cover = next(c for c in subsets(g) if all(c & z for z in present))
        packing = packings[next(u for u in supports if u & g == u)]
        assert cover.bit_count() <= 2 * len(packing)
        return cover, packing

    if n == 6:
        old_masks = [sum(label for (i, j), label in edge.items() if j != 5)]
    else:
        general_pieces(full, triangles, optimal)
        old_masks = [sum(edge[e] for e in combinations(v, 2))
                     for size in range(2, n) for v in combinations(range(n), size)]
    total = trivial = accepted = one = both = nontrivial = certified = 0
    verified = minimal_count = 0
    example = False
    for g in subsets(full):
        present = tuple(z for z in triangles if z & g == z)
        for mask in old_masks:
            h = mask & g
            f = g ^ h
            crossed = [z for z in present if z & h and z & f]
            if not crossed:
                continue
            assert all((z & h).bit_count() == 1 for z in crossed)
            base_cover, base_pack = optimal(h)
            k = len(base_pack)
            s = 2 * k - base_cover.bit_count()
            boundary = (1 << len(crossed)) - 1
            domain = tuple(subsets(boundary))
            used = {x: union(crossed[z.bit_length() - 1] for z in atoms(x)) for x in domain}
            old = {x: u & h for x, u in used.items()}
            ydomain = tuple(subsets(old[boundary]))
            pairs = [x for x in domain if (used[x] & f).bit_count() == 2 * x.bit_count()]
            cover = {y: y | optimal(h ^ y)[0] for y in ydomain}
            packing = {y: optimal(h ^ y)[1] for y in ydomain}
            for t in range(s // 2 + 1):
                total += 1
                # Construct the two families directly from sizes of witnesses.
                need = k - t
                gain = {y: len(packing[y]) + y.bit_count() for y in ydomain}
                p = minimal(x for x in pairs if gain[old[x]] < need + x.bit_count())
                c = minimal(x for x in domain if cover[old[x]].bit_count() > 2 * need)
                trivial += not (p and c)
                dp, dc = depths(p, domain), depths(c, domain)
                passed = all(dp[x] + dc[x] <= x.bit_count() for x in domain)
                if n == 5:
                    a = minimal(y for y in ydomain if cover[y].bit_count() > 2 * need)
                    da = depths(a, ydomain)
                    limits = {x: da[y] + x.bit_count() - y.bit_count() for x, y in old.items()}
                    assert all(dc[x] <= limits[x] for x in domain)
                    for x, y in old.items():
                        if y == union(z for z in a if z & y == z):
                            assert dc[x] == limits[x]
                    for x in obstructions(p, c, domain):
                        minimal_count += 1
                        y = old[x]
                        assert dc[x] == limits[x] and dp[x] + da[y] > y.bit_count()
                        pack_loss = need + x.bit_count() - gain[y]
                        cover_loss = cover[y].bit_count() - 2 * need
                        assert min(pack_loss, cover_loss) > 0
                        excess = dp[x] + dc[x] - pack_loss - cover_loss
                        assert excess >= 1 + need + len(packing[y]) - optimal(h ^ y)[0].bit_count()
                elif p and c:
                    # Directly test both inequalities for every pair of subsets.
                    def supermod(value):
                        return all(value[x] + value[y] <= value[x & y] + value[x | y]
                                   for x, y in combinations(ydomain, 2))

                    ok_a = supermod({x: cover[x].bit_count() for x in ydomain})
                    ok_b = supermod({x: k - len(packing[x]) for x in ydomain})
                    assert passed or not (ok_a and ok_b)
                    if passed:
                        certified += 1
                        one += not (ok_a and ok_b)
                        both += not (ok_a or ok_b)
                        if h == mask ^ edge[0, 1] and f == sum(edge[j, 5] for j in (0, 2, 3, 4)):
                            assert not ok_a and not ok_b
                            example = True
                    for x, y in old.items():
                        if dp[x] + dc[x] > x.bit_count():
                            assert dp[x] + dc[x] - max(0, need - len(packing[y])) - max(
                                0, cover[y].bit_count() - 2 * need) >= 2

                # Check every admissible partition and every maximal matching.
                exists = False
                for j in domain:
                    i = boundary ^ j
                    if not allows(c, j) or not allows(p, i):
                        continue
                    exists = True
                    for m in pairs:
                        if m & j:
                            continue
                        selected = used[m] & f
                        if any(not (selected & crossed[z.bit_length() - 1]) for z in atoms(i ^ m)):
                            continue
                        verified += 1
                        reps = {z & h: z for idx, z in enumerate(crossed) if m >> idx & 1}
                        ext_c, ext_p = optimal(f ^ selected)
                        pack = packing[old[m]] + tuple(reps.values()) + ext_p
                        hit = cover[old[j]] | selected | ext_c
                        assert union(pack) & ~g == 0 and all(z in present for z in pack)
                        assert union(pack).bit_count() == 3 * len(pack)
                        assert not hit & ~g and all(hit & z for z in present)
                        assert len(pack) >= need + m.bit_count() + len(ext_p)
                        assert cover[old[j]].bit_count() <= 2 * need
                        assert optimal(g)[0].bit_count() <= hit.bit_count() <= 2 * len(pack)
                        assert len(pack) <= len(optimal(g)[1])
                assert not passed or exists
                accepted += exists
                nontrivial += bool(exists and p and c)
    if n == 6:
        data = total, trivial, total - trivial, certified, one, both, total - trivial - certified
        assert example and verified == 61135
        assert data == (22933, 19418, 3515, 1740, 540, 240, 1775)
        print("Six vertices, total, trivial, nontrivial, pass, at least one failure, both, residual", data)
    else:
        data = total, accepted, nontrivial, total - accepted
        assert (minimal_count, verified) == (2445, 10365)
        assert data == (10335, 8380, 60, 1955)
        print("Five vertices, total, feasible, nontrivial feasible, infeasible", data)
        print("Minimal occurrence failures with projection and excess checked", minimal_count)
    print(f"Concrete partition and maximal matching checks on {n} vertices", verified)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    four()
    numerical()
    pair_obstructions()
    graph_checks(5)
    graph_checks(6)
    print("PASS")
