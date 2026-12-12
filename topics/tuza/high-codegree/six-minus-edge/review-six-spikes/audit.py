"""Independently validate core triangle literals, envelope dominance, and product cover."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import sys


def read(path):
    return [line.split() for line in path.read_text().splitlines() if line.strip()]


def edge(a, b):
    return tuple(sorted((a, b)))


def triangle_edges(t):
    return frozenset(edge(a, b) for a, b in combinations(t, 2))


def project(es, ports):
    return sum(1 << i for i, e in enumerate(ports) if e in es)


def verify_core(v, states):
    charge, *c = v[:5]
    bought, packed, tri = v[5:8]
    purchase, positions = v[8:12], v[12:16]
    assert len(v) == 16 and sorted(positions) == list(range(4))
    core = list(combinations(range(6), 2))[:-1]
    cc = list(combinations(range(4), 2))
    spike_ports = {
        c: [edge(c, 6 + k) for k, pair in enumerate(cc) if c in pair] for c in range(4)
    }
    edges = set(core).union(*spike_ports.values())
    core_tris = [
        triangle_edges(t)
        for t in combinations(range(6), 3)
        if triangle_edges(t) <= set(core)
    ]
    spike_tris = [triangle_edges((a, b, 6 + k)) for k, (a, b) in enumerate(cc)]
    assert len(core_tris) == 16 and len(edges) == 26
    all_tri = set(core_tris + spike_tris)
    assert all_tri == {
        s for t in combinations(range(12), 3) if (s := triangle_edges(t)) <= edges
    }

    def unpack(n, seq):
        assert 0 <= n < 1 << len(seq)
        return {e for k, e in enumerate(seq) if n >> k & 1}

    X = unpack(bought, core)
    for i, m in enumerate(purchase):
        X.update(unpack(m, spike_ports[i]))
    target = unpack(packed, core)

    def partition(rest):
        if not rest:
            return []
        for t in core_tris:
            if t <= rest and (more := partition(rest - t)) is not None:
                return [t] + more

    P = partition(target)
    assert P is not None
    P.extend(unpack(tri, spike_tris))
    used = set().union(*P)
    assert (X or P) and len(used) == 3 * len(P) and charge == len(X) - 2 * len(P)
    missed = set().union(*(t for t in all_tri if not t & X))
    assert not missed & used
    for col, i in zip(c, positions):
        # For occupied edges the wing must cover all local incident triangles.
        ports = [edge(i, 4), edge(i, 5)] + spike_ports[i]
        codes = []
        for q in permutations(ports[2:]):
            qq = ports[:2] + list(q)
            codes.append(
                (project(used, qq) << 10)
                | (project(used | missed, qq) << 5)
                | project(X, qq)
            )
        assert states[col] == min(codes), (v, col, i, min(codes), states[col])
    return (charge, *c)


def check(directory, prices):
    rows = [[int(v) for v in line] for line in read(prices)]
    envelope = {tuple(r[:7]): r[7:] for r in rows}
    assert len(envelope) == len(rows)
    states = dict(tuple(map(int, line)) for line in read(directory / "states.tsv"))
    columns = sorted(states)
    assert all(len(r) == len(columns) for r in envelope.values())
    templates = [
        verify_core(list(map(int, row)), states)
        for row in read(directory / "templates.tsv")
    ]
    temp = set(templates)
    assert len(templates) == len(temp)
    maxima = [
        envelope[tuple(map(int, row))] for row in read(directory / "maximal-groups.tsv")
    ]
    for p in envelope.values():
        assert any(all(v <= z for v, z in zip(p, w)) for w in maxima)
    groups = {}
    for row in read(directory / "groups.tsv"):
        g, *members = map(int, row)
        assert g not in groups and len(members) == len(set(members)) and members
        assert all(0 <= i < len(maxima) for i in members)
        groups[g] = frozenset(members)
    assert groups[0] == frozenset(range(len(maxima)))
    inv = {v: k for k, v in groups.items()}
    assert len(inv) == len(groups)
    nodes = {}
    for row in read(directory / "nodes.tsv"):
        quad = tuple(map(int, row[:4]))
        assert quad == tuple(sorted(quad)) and quad not in nodes
        nodes[quad] = (row[4], *map(int, row[5:]))
    pos = {k: i for i, k in enumerate(columns)}

    @cache
    def split(g, col):
        out = defaultdict(set)
        for i in groups[g]:
            out[maxima[i][pos[col]]].add(i)
        return {q: frozenset(s) for q, s in out.items()}

    visits = set()
    edges = Counter()
    checks = Counter()
    used_templates = set()

    def visit(t, parent_size=None):
        vol = 1
        for g in t:
            vol *= len(groups[g])
        if parent_size is not None:
            assert vol < parent_size, (t, parent_size, vol)
        if t in visits:
            return
        visits.add(t)
        k, *args = nodes[t]
        checks[k] += 1
        if k == "B":
            axis, l, r = args
            assert 0 <= axis < 4
            old = groups[t[axis]]
            assert groups[l].isdisjoint(groups[r]) and (groups[l] | groups[r]) == old
            for i in (l, r):
                u = list(t)
                u[axis] = i
                edges["cut"] += 1
                visit(tuple(sorted(u)), vol)
            return
        assert k in ("L", "S") and tuple(args) in temp
        used_templates.add(tuple(args))
        d, *cols = args
        parts = [split(g, c) for g, c in zip(t, cols)]
        if k == "L":
            assert d + sum(max(s) for s in parts) <= 0
            return
        for v in product(*(s.keys() for s in parts)):
            if d + sum(v) <= 0:
                edges["paid combination"] += 1
                continue
            child = tuple(sorted(inv[s[a]] for s, a in zip(parts, v)))
            edges["recurse"] += 1
            visit(child, vol)

    visit((0, 0, 0, 0))
    assert visits == set(nodes) and temp == used_templates
    print(
        f"{len(states)} columns, {len(temp)} explicit core literals, {len(envelope)} envelopes, {len(maxima)} referenced witnesses, {len(groups)} groups"
    )
    print(f"{len(visits)} nodes; kinds={dict(checks)}, decisions={dict(edges)}")


if __name__ == "__main__":
    check(Path(sys.argv[1]), Path(sys.argv[2]))
