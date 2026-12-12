"""Reconstruct every overlap of two marked complete stars; replay the four reductions."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import argparse
import json

from catalogue import adjacent_spokes, known_graph, vertices


def sides(adj):
    return frozenset((a, b) for a, nb in enumerate(adj) for b in vertices(nb) if a < b)


def edge(a, b):
    return tuple(sorted((a, b)))


def link(E, center):
    return {b if a == center else a for a, b in E if center in (a, b)}


def induced(E, support):
    return frozenset((a, b) for a, b in E if a in support and b in support)


def link_maps(source, target, source_roles, target_roles):
    c, peer, alternate = source_roles
    C, P, A = target_roles
    left, right = link(source, c), link(target, C)
    if len(left) != len(right):
        return
    left_induced, right_induced = induced(source, left), induced(target, right)
    fixed = {peer: P, alternate: A}
    assert fixed.keys() <= left and set(fixed.values()) <= right
    # Enumerate all bijections of the complete center links, fixing the two roles.
    candidate = {}
    for u in left:
        d = len(link(left_induced, u))
        candidate[u] = [v for v in right if len(link(right_induced, v)) == d]
    if any(v not in candidate[u] for u, v in fixed.items()):
        return
    todo = sorted(left - fixed.keys(), key=lambda u: (len(candidate[u]), u))
    def visit(k):
        if k == len(todo):
            moved = {edge(fixed[a], fixed[b]) for a, b in left_induced}
            if moved == right_induced:
                yield {c: C, **fixed}
            return
        u = todo[k]
        for v in candidate[u]:
            if v in fixed.values():
                continue
            if any((edge(u, a) in left_induced) != (edge(v, b) in right_induced)
                   for a, b in fixed.items()):
                continue
            fixed[u] = v
            yield from visit(k + 1)
            del fixed[u]
    yield from visit(0)


def full_overlap(source, target, roles, image_roles, base):
    c, peer, alternate = roles
    C, P, A = image_roles
    # The incoming peer's private neighbors that are adjacent to the alternate
    # must coincide with exactly this set in the previously recorded alternate star.
    forced_source = (link(source, peer) & link(source, alternate)) - link(source, c) - {c}
    forced_target = (link(target, P) & link(target, A)) - link(target, C) - {C}
    if len(forced_source) != len(forced_target):
        return
    used_source = set().union(*source)
    used_target = set().union(*target)
    for order in permutations(sorted(forced_target)):
        renaming = base | dict(zip(sorted(forced_source), order))
        fresh = sorted(used_source - renaming.keys())
        # Every remaining source vertex is adjacent to peer and nonadjacent to alternate.
        assert all(v in link(source, peer) and v not in link(source, alternate) for v in fresh)
        start = 20 if max(used_target) < 20 else max(used_target) + 1
        renaming.update((v, start + j) for j, v in enumerate(fresh))
        assert len(set(renaming.values())) == len(renaming)
        image = {edge(renaming[a], renaming[b]) for a, b in source}
        union = image | target
        for side, center in ((source, c), (source, peer)):
            star = link(side, center) | {center}
            moved = {renaming[v] for v in star}
            if (link(union, renaming[center]) | {renaming[center]} != moved or
                {edge(renaming[a], renaming[b]) for a,b in induced(side, star)} != induced(union, moved)):
                break
        else:
            if all(link(union, v) == link(target, v) and
                   induced(union, link(target, v)) == induced(target, link(target, v)) for v in (C, A)):
                yield frozenset(union), len(forced_source)


def packing_check(E, W, centers):
    selected = set(map(tuple, W['selected']))
    assert len(selected) == len(W['selected']) and selected <= E
    spent = set()
    for t in W['packing']:
        assert len(t) == len(set(t)) == 3
        tri = set(combinations(sorted(t), 2))
        assert tri <= E and spent.isdisjoint(tri)
        spent.update(tri)
    assert len(selected) <= 2 * len(W['packing'])
    marks = spent - selected
    assert marks
    offstar = []
    for a, b in marks:
        neighbours = link(E, a) & link(E, b)
        if not {a, b} & centers:
            assert len(neighbours) == 5
            offstar.append([a, b])
        assert all(selected & set(combinations(sorted((a, b, w)), 2)) for w in neighbours)
    return dict(packed=len(W['packing']), selected=len(selected), marks=len(marks), saturated_offstar=sorted(offstar))


def verify(keys, data):
    patterns = {i: (sides(known_graph(r)), adjacent_spokes(known_graph(r))) for i, r in keys}
    combined = json.loads(data.read_text()) if data.is_file() else None
    if combined is not None:
        assert all(row['index'] in patterns for row in combined)
    summaries = {}
    for i, (target, original) in patterns.items():
        assert original == [(0, 6)]
        target_roles = (0, 6, 1)
        pairs, sources, merged, common = Counter(), Counter(), set(), set()
        for j, (source, source_spokes) in patterns.items():
            for c, q in source_spokes:
                roles = (c, 1-c, q)
                for partial in link_maps(source, target, roles, target_roles):
                    pairs[j] += 1
                    for G, n in full_overlap(source, target, roles, target_roles, partial):
                        merged.add(G)
                        common.add(n)
                        sources[j] += 1
        summaries[i] = dict(star_maps=dict(pairs), full_maps=dict(sources), shared_private=sorted(common), graphs=len(merged))
        if merged:
            if combined is None:
                archived = json.loads((data/f'glued-{i}.json').read_text())
                certs = json.loads((data/f'glued-{i}-certs.json').read_text())
            else:
                certs = [row for row in combined if row['index'] == i]
                archived = [row['edges'] for row in certs]
            graphs = [frozenset(map(tuple, row)) for row in archived]
            assert len(set(graphs)) == len(graphs) and set(graphs) == merged
            assert len(certs) == len(graphs)
            summaries[i]['reductions'] = [packing_check(E, W, {0,1,6}) for E, W in zip(graphs, certs)]
        elif combined is not None:
            assert all(row['index'] != i for row in combined)
    return summaries


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('unresolved', type=Path)
    ap.add_argument('data', type=Path)
    args = ap.parse_args()
    if not __debug__:
        ap.error('enable assertions')
    print(json.dumps(verify(json.loads(args.unresolved.read_text()), args.data), indent=2))
