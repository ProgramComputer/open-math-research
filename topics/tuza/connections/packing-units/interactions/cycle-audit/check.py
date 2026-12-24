"""Replay the demand construction on graph6 inputs. Python 3.10+, no -O."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
import sys

F = frozenset
counts = Counter()


@cache
def clique(vertices):
    return F(F(e) for e in combinations(vertices, 2))


def ends(edges):
    return F().union(*edges)


@cache
def choices(q):
    """Minimum clique covers by direct enumeration."""
    faces = [clique(F(t)) for t in combinations(q, 3)]
    for cost in range(5):
        out = [F(u) for u in combinations(clique(q), cost)
               if all(t.intersection(u) for t in faces)]
        if out:
            assert cost == 2 * (len(q) - 3)
            return out
    raise AssertionError


def max_packings(ts):
    """Skip one edge or pick its unique covering triangle in the packing."""
    @cache
    def branches(live):
        if not live:
            return [((), F())]
        e = next(iter(live[0]))
        best = branches(tuple(t for t in live if e not in t))
        for t in live:
            if e not in t:
                continue
            prior = branches(tuple(z for z in live if not z & t))
            if len(prior[0][0]) + 1 < len(best[0][0]):
                continue
            if len(prior[0][0]) + 1 > len(best[0][0]):
                best = []
            best = best + [((t,) + p, t | used) for p, used in prior]
        return best
    result = branches(ts)
    branches.cache_clear()
    return result


def orient(n, edges):
    """Direct leaves inward. Return None if a remaining degree exceeds two."""
    adj = {i: set() for i in range(n)}
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    out = {}
    while (i := next((i for i, s in adj.items() if len(s) <= 1), None)) is not None:
        s = adj.pop(i)
        if s:
            j, = s
            adj[j].remove(i)
            out[i] = j
    if any(len(s) != 2 for s in adj.values()):
        return None
    while adj:
        i = start = next(iter(adj))
        previous = None
        while True:
            j = next(j for j in adj.pop(i) if j != previous)
            previous = i
            out[i] = j
            i = j
            if i == start:
                break
    return out


def build(ts, k, os, vs, bases, tips, groups, initial, sparse):
    n = len(os)
    paid = set(initial)
    pairs = {}
    triples = {}
    links = set()
    marked = []
    for owners, triangles in groups.items():
        live = [t for t in triangles if not t & paid]
        if not live:
            continue
        links.update(combinations(owners, 2))
        if len(owners) == 3:
            triples[owners], = live
            continue
        i, j = owners
        pairs[i, j] = pairs[j, i] = live
        if len(bases[i]) == len(bases[j]) == 1 and not F.intersection(*live):
            # Distinct cross triangles share an edge exactly when they share a spoke.
            marked.append((i, j))
    touched = set(i for p in marked for i in p)
    assert len(touched) == 2 * len(marked)
    counts['unit cover assignments'] += 1
    out = orient(n, links)
    if out is None:
        assert not sparse
        return False
    counts['accepted assignments'] += 1
    counts['accepted beyond intersection test'] += not sparse
    counts['accepted with marks'] += bool(marked)
    # Repeatedly deleting sources leaves exactly the vertices on directed cycles.
    core = set(out)
    while core != (next_core := {out[i] for i in core if out[i] in core}):
        core = next_core
    counts['accepted with a cycle'] += bool(core)
    counts['accepted with triples'] += bool(triples)
    special = {}
    for cycle, t in triples.items():
        assert {out[i] for i in cycle} == set(cycle)
        if touched.intersection(cycle) or any(not bases[i] for i in cycle):
            continue
        candidates = [i for i in cycle if len(bases[i]) == 1]
        if candidates:
            counts['special type 2'] += 1
            i = candidates[0]
            j, = [j for j in cycle if i != j and ends(bases[i]) & vs[j]]
        else:
            counts['special type 3'] += 1
            i, j = next((i, j) for i in cycle for j in cycle if i != j
                        and all(u & t & os[i] for u in pairs.get((i, j), ())))
        if out[i] != j:
            out.update({out[h]: h for h in cycle})
        assert out[i] == j
        special[i], = os[i] & t
    assert {tuple(sorted(z)) for z in out.items()} == links
    assert len(out) == len(links)
    for i, j in marked:
        head = j if out.get(i) == j else i
        paid.update(os[head])
    for i, x in enumerate(os):
        j = out.get(i)
        if not bases[i]:
            if j is None:
                paid.update(list(x)[:2])
            else:
                paid.update(e for e in x if e & vs[j])
        if len(bases[i]) == 3:
            options = x.intersection(*pairs.get((i, j), ()))
            e = special[i] if i in special else next(iter(options))
            assert e in options
            paid.update((e, (vs[i] | tips[i]) - e))
        elif i in special:
            paid.add(special[i])
    for i, j in out.items():
        if i in touched or i in special or len(bases[i]) != 1:
            continue
        live = [t for t in pairs.get((i, j), ()) if not t & paid]
        if live:
            paid.add(next(iter((os[i] | os[j]).intersection(*live))))
    assert len(paid) <= 2 * k
    assert all(paid & t for t in ts)
    assert paid <= F().union(*ts)
    return True


def inspect(ts, cliques, packing, used):
    counts['packings'] += 1
    units = [q for q in cliques if len(clique(q) & used) == 3 * (len(q) - 3)
             and sum(x <= clique(q) for x in packing) == len(q) - 3]
    d = used - F().union(*map(clique, units))
    os = [x for x in packing if x & d]
    assert len(d) == 3 * len(os)
    vs = list(map(ends, os))
    n = len(os)
    bases = [set() for x in os]
    tips = [set() for x in os]
    groups = defaultdict(list)
    for t in ts:
        if not t & d:
            assert any(t <= clique(q) for q in units)
        elif t not in os:
            owners = tuple(i for i, x in enumerate(os) if t & x)
            if len(owners) == 1:
                i, = owners
                bases[i].update(t & d)
                tips[i].update(ends(t) - vs[i])
            else:
                groups[owners].append(t)
    assert all(len(b) <= 1 or len(b) == 3 and len(t) == 1 for b, t in zip(bases, tips))
    sparse = orient(n, ((i, j) for i, j in combinations(range(n), 2) if vs[i] & vs[j])) is not None
    pre = F().union(*(b for b in bases if len(b) == 1))
    marked = set()
    for owners, triangles in groups.items():
        if len(owners) != 2:
            continue
        i, j = owners
        for h in owners:
            if len(bases[h]) == 3:
                assert os[h].intersection(*triangles)
        live = [t - d for t in triangles if not t & pre]
        if len(bases[i]) == len(bases[j]) == 1 and live:
            cross = F().union(*live)
            if any(e.isdisjoint(f) for e, f in combinations(cross, 2)):
                assert not marked.intersection(owners)
                marked.update(owners)
                counts['marks before unit covers'] += 1
                if (tips[i] | tips[j]) - (vs[i] | vs[j]):
                    counts['outside-tip marks'] += 1
                    assert len(cross) == 2
                    e, f = cross
                    assert any(len(a) == len(b) == 4 and e <= a and f <= b and len(a & b) == 2
                               for a, b in product(units, repeat=2))
    accepted = False
    for chosen in product(*(choices(q) for q in units)):
        if build(ts, len(packing), os, vs, bases, tips, groups, pre.union(*chosen), sparse):
            accepted = True
    counts['accepted packings'] += accepted
    counts['accepted packings beyond intersection test'] += accepted and not sparse
    return sparse, accepted


@cache
def subsets(n):
    return {r: [F(s) for s in combinations(range(n), r)] for r in (3, 4, 5)}


def instance(n, graph):
    counts['graphs'] += 1
    ts = tuple(clique(q) for q in subsets(n)[3] if clique(q) <= graph)
    qs = [q for r in (4, 5) for q in subsets(n)[r] if clique(q) <= graph]
    packings = max_packings(ts)
    sparse, accepted = zip(*(inspect(ts, qs, p, used) for p, used in packings))
    if any(accepted) and not any(sparse):
        counts['graphs beyond all intersection tests'] += 1
    return len(packings), any(sparse), any(accepted)


def examples():
    units = ['acpq', 'bdpq', 'aers', 'bfrs']
    old = units + ['vab', 'vcd', 'vef']
    new = ['apq', 'bdq', 'aes', 'brs', 'vac', 'vbf', 'cdp', 'efr']
    for r in 'rp':
        def edge_set(words):
            return F().union(*(clique(F(t.replace('r', r))) for t in words))
        assert len(edge_set(new)) == 24 and edge_set(new) <= edge_set(old)
    for n in (9, 11, 13):
        g = F().union(*(clique(F((0, i, i + 1))) for i in range(1, n - 1)))
        assert instance(n, g) == (1, False, True)
    print('both repackings and three cones passed', flush=True)


def scan(file):
    counts.clear()
    with open(file, 'rb') as source:
        for raw in source:
            line = raw.rstrip(b'\r\n')
            n = line[0] - 63
            assert 0 <= n <= 12 and len(line) == 1 + (n * (n - 1) // 2 + 5) // 6
            pairs = (F((x, y)) for y in range(n) for x in range(y))
            graph = F(e for i, e in enumerate(pairs) if line[1 + i // 6] - 63 & (32 >> (i % 6)))
            instance(n, graph)
    print(file, dict(counts), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    examples()
    for name in sys.argv[1:]:
        scan(name)
