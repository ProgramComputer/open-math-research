"""Construct and validate the global cut certificates. Python 3.10+, no packages.

Pass vertices as strings, excluding 'x'. The packing-rank hypotheses are
external. The routine checks the resulting set of edges and packing directly.
"""
from importlib import util
from pathlib import Path
from collections import defaultdict
from itertools import product

spec = util.spec_from_file_location("local_cut", Path(__file__).with_name("cut-check.py"))
core = util.module_from_spec(spec)
spec.loader.exec_module(core)
edge, triangle, faces = core.edge, core.triangle, core.faces


def construct(heads, owners, extra, matching, reverse=False):
    """Return the purchases, disjoint-path lift, cut and paths for this input.

    owners consists of triples (first head, second head, exterior tip).
    The old graph is the union of owner triangles, extra edges and matching.
    """
    if not __debug__:
        raise ValueError("Assertions must be enabled.")
    heads, owners = set(heads), list(owners)
    m = {edge(*f) for f in matching}
    assert len(set().union(*m)) == 2 * len(m) and not set().union(*m) & heads
    graph = set().union(*(triangle(*o) for o in owners))
    assert len(graph) == 3 * len(owners) and not graph & m
    graph |= m | {edge(*f) for f in extra}
    assert "x" not in (set().union(*graph) | heads)
    assert all(u in heads and v in heads and t not in heads for u, v, t in owners)
    assert {edge(u, v) for u, v, _ in owners} == {f for f in graph if set(f) <= heads}
    contacts = defaultdict(set)
    for tri in faces(graph):
        inside = heads.intersection(tri)
        assert inside
        if len(inside) == 1:
            contacts[edge(*(set(tri) - heads))].update(inside)
    rows = {a for f in contacts if f not in m for a in contacts[f]}
    assert not any(set(f) <= rows for f in graph)

    def base(a, b):
        return ("base", a, b)

    by_leg = {}
    tip = {}
    for u, v, t in owners:
        if v in rows:
            u, v = v, u
        if u in rows:
            b = base(u, v)
            tip[b] = t
            by_leg[u, t] = b
    marked = {}
    for f in m:
        options = contacts.get(f, set()) - rows
        if options:
            marked[f] = sorted(options, reverse=reverse)[0]
    exposed = set().union(*marked)
    active = {by_leg[a, t] for f in contacts if f not in m
              for a in contacts[f] for t in f}
    alternate = set()
    forbidden = set()
    for tri in faces(graph):
        inside = heads.intersection(tri)
        if len(inside) != 2 or not inside & rows:
            continue
        a, = inside & rows
        b, = inside - rows
        t, = set(tri) - heads
        u = base(a, b)
        if tip[u] != t:
            if (a, t) in by_leg:
                alternate.add((u, by_leg[a, t]))
            else:
                forbidden.add(u)
    good = active - forbidden
    sinks = forbidden | {u for u in tip if u not in good and tip[u] not in exposed}
    sources = set(good)
    arcs = {(u, v) for u, v in alternate if u not in sinks and v not in sources}
    witness, exceptional = {}, {}
    for f, choices in sorted(contacts.items()):
        label = ("label", *f)
        sources.add(label)
        for a in sorted(choices):
            if f in marked:
                a = marked[f]
                dest = ("private", *f)
            else:
                legs = [by_leg[a, t] for t in f if (a, t) in by_leg]
                assert legs
                rest = [u for u in legs if u not in good]
                dest = ("row", a)
                if rest:
                    assert set(rest) <= sinks
                    rest.sort(reverse=reverse)
                    dest = min(rest, key=lambda u: tip[u] in exposed)
                    if f not in m:
                        assert len(rest) == 2 and set(rest) <= forbidden
                        other, = set(rest) - {dest}
                        exceptional[label, dest] = other
            sinks.add(dest)
            arcs.add((label, dest))
            witness[label, dest] = (a, *f)
            if f in marked:
                break
    cut, reached, paths = core.mincut(set(tip) | sinks | sources, arcs,
                                      sources, sinks, min_vertices=2)
    switched = reached & set(tip)
    paid = set()
    for v in cut:
        kind, a, *tail = v
        if kind == "row":
            paid.add(edge("x", a))
        elif kind == "base" and v not in switched:
            paid.add(edge(a, tip[v]))
        else:
            paid.add(edge(a, *tail))
    for u, v, t in owners:
        if v in rows:
            u, v = v, u
        exchange = base(u, v) in switched and ("row", u) in cut
        paid.add(edge(u, t if exchange else v))
    augmented = graph | {edge("x", a) for a in heads}
    assert paid <= augmented and len(paid) <= len(owners) + len(cut)
    assert all(triangle(*tr) & paid for tr in faces(augmented))

    used, lifted = set(), []
    def insert(*tr):
        edges = triangle(*tr)
        assert edges <= graph and not used & edges, tr
        used.update(edges)
        lifted.append(tr)

    ends = {path[-1]: i for i, path in enumerate(paths)}
    done = set()
    for i, path in enumerate(paths):
        first, last = path[0], path[-1]
        if last not in tip:
            insert(*witness[first, last])
        elif tip[last] not in exposed:
            insert(*last[1:], tip[last])
        elif first[0] == "label":
            mate = exceptional[first, last]
            insert(last[1], last[2], mate[2])
            if mate in ends:
                assert paths[ends[mate]][0] in good
                insert(*witness[first, last])
                done.add(ends[mate])
        else:
            continue
        done.add(i)
    options = {}
    for i, path in enumerate(paths):
        if i in done:
            continue
        assert path[0] in good
        for prev, slot in zip(path, path[1:]):
            t = tip[slot]
            assert t in exposed
            a = slot[1]
            for b in (prev[2], slot[2]):
                if edge(b, t) not in used:
                    options[i, edge(b, t)] = (a, b, t)
    choice, _, _ = core.matching(options)
    assert len(choice) + len(done) == len(paths)
    for index in sorted(choice):
        insert(*options[index])
    assert len(lifted) == len(paths) == len(cut)
    return paid, lifted, cut, paths


def small():
    for more, ru, st, reverse in product(
        [False, True], ["", "a", "d", "c", "ac", "ad"],
        ["", "a", "d", "h", "dh", "ad"], [False, True]
    ):
        owners = [tuple(s) for s in ("abR", "ahS", "bhV", "apP", "aqQ", "pqS",
                                     "dcR", "deS")]
        extra = ["RS", "PQ", "aV"]
        m = []
        if more:
            owners.append(tuple("ceW"))
            extra.append("dW")
        if ru:
            extra.extend(a + "U" for a in ru)
            m.append("RU")
        if st:
            extra.extend(a + "T" for a in st)
            m.append("ST")
        heads = set("abhpqdec")
        paid, lift, cut, paths = construct(heads, owners, extra, m, reverse)
        assert len(cut) <= len(owners)
        yield len(owners), len(m), len(lift), len(paid)


def shared_case():
    owners = "abR ahS bhV adT aeX deR fpR fqS pqW klS".split()
    heads = set("abhdefpqkl")
    labels = ["RI", "SJ"]
    extra = ["RS", "TX", "aV", "fW", "bI", "kJ"]
    graph = set().union(*(triangle(*t) for t in owners))
    graph.update(edge(*e) for e in extra)
    spokes = {edge("x", a) for a in heads}
    m = {edge(*e) for e in labels}
    ranks = tuple(core.rank(faces(g)) for g in (
        graph | m, graph, graph | spokes, graph | m | spokes
    ))
    assert ranks[:3] == (10, 10, 10)
    assert ranks[3] >= 12
    print("shared-label ranks F, F-M, K, F+xU", *ranks)
    for reverse in [False, True]:
        paid, lift, cut, paths = construct(heads, owners, extra, labels, reverse)
        assert len(cut) <= len(owners)
        print("shared-label reversed, paths, cost", int(reverse), len(paths), len(paid))


def main():
    shared_case()
    print("q |M| paths cost copies")
    from collections import Counter
    for row, count in sorted(Counter(small()).items()):
        print(*row, count)
    # Reuse the generators for the cyclic examples without changing the
    # existing proof checker. Their rank certificates are checked separately.
    def process(name, owners, extra, labels, pairs):
        heads = {h for a, b, _ in owners for h in (a, b)}
        for reverse in [False, True]:
            paid, lift, cut, paths = construct(heads, owners, extra, labels, reverse)
            assert len(cut) <= len(owners)
            print(name, int(reverse), len(owners), len(lift), len(paid))
    print("case reversed q paths cost")
    core.terminal(check=process)
    core.six(check=process)
    core.six(mixed=True, head_triangle=True, check=process)


if __name__ == "__main__":
    main()
