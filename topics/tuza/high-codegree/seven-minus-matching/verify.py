"""Check the three possible roles of a center in K7 minus a two-edge matching."""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
TIPS = range(4)
SLOTS = range(5)
EDGES = list(combinations(SLOTS, 2))
EDGE_ENDS = [(1 << a) | (1 << b) for a, b in EDGES]
INCIDENT = [sum(1 << e for e, ends in enumerate(EDGE_ENDS) if q & ends) for q in range(32)]
TRIANGLES = [sum(1 << EDGES.index(edge) for edge in combinations(t, 2))
             for t in combinations(SLOTS, 3)]
ABSENT = 5
MISSING = {(0, 1), (2, 3)}
RIM_ACTIONS = [p for p in permutations(TIPS)
               if {tuple(sorted((p[a], p[b]))) for a, b in MISSING} == MISSING]
SLOT_ACTIONS = [(p + (ABSENT,), [1 << EDGES.index(tuple(sorted((p[a], p[b]))))
                                    for a, b in EDGES]) for p in permutations(SLOTS)]


def require(test, reason):
    if not test:
        raise ValueError(reason)


def sites(bounded_spokes):
    """Represent each labelled site up to slot permutations and rim automorphisms."""
    seen_graphs = set()
    for graph in range(1 << 10):
        if graph in seen_graphs:
            continue
        graph_edges = [e for e in range(10) if graph & (1 << e)]
        automorphisms = []
        for perm, edge_mapping in SLOT_ACTIONS:
            image = sum(edge_mapping[e] for e in graph_edges)
            seen_graphs.add(image)
            if image == graph:
                automorphisms.append(perm)
        degree = [(graph & INCIDENT[1 << v]).bit_count() for v in SLOTS]
        seen_parents = set()
        for parents in product(range(6), repeat=4):
            if parents in seen_parents:
                continue
            seen_parents.update(tuple(p[parents[b]] for b in rim)
                                for p in automorphisms for rim in RIM_ACTIONS)
            spoke_counts = [degree[v] + parents.count(v) for v in SLOTS]
            if all(n != 1 and (not bounded_spokes or n <= 5) for n in spoke_counts):
                yield graph, parents


@cache
def local_choices(graph):
    """Return all triples (non-spoke edges selected, matching ends, local cost before selecting spokes)."""
    packed_sets = {0}
    for t in TRIANGLES:
        if graph & t == t:
            packed_sets.update([edges | t for edges in packed_sets if not edges & t])
    choices = []
    for packed in packed_sets:
        matchings = [(0, 0)]
        for e, ends in enumerate(EDGE_ENDS):
            if (graph ^ packed) & (1 << e):
                matchings.extend([(edges | (1 << e), vertices | ends)
                                  for edges, vertices in matchings if not vertices & ends])
        for matched, vertices in matchings:
            choices.append((packed | matched, vertices,
                            packed.bit_count() // 3 - matched.bit_count()))
    return choices


@cache
def full_cost(graph, spent, required):
    best = 99
    for edges, matched_vertices, cost in local_choices(graph):
        if matched_vertices & spent:
            continue
        for selected in range(32):
            if required & ~selected or (graph ^ edges) & ~INCIDENT[selected]:
                continue
            best = min(best, cost + selected.bit_count())
    return best


@cache
def matching_size(graph, available):
    if not available:
        return 0
    first = available & -available
    rest = available ^ first
    best = matching_size(graph, rest)
    for e, ends in enumerate(EDGE_ENDS):
        if ends & first and graph >> e & 1 and not ends & ~available:
            best = max(best, 1 + matching_size(graph, available ^ ends))
    return best


def role_cost(graph, parents, free_tips, unselected_tips):
    best = 99
    # Each chosen contact triangle needs a free tip spoke and a distinct exterior parent.
    for chosen in range(16):
        if chosen & ~free_tips:
            continue
        used = [parents[b] for b in TIPS if chosen >> b & 1]
        if ABSENT in used or len(set(used)) != len(used):
            continue
        spent = sum(1 << p for p in used)
        required = 0
        for b, p in enumerate(parents):
            if p != ABSENT and (unselected_tips & ~chosen) >> b & 1:
                required |= 1 << p
        partial = (required | spent).bit_count() - matching_size(graph, required & ~spent)
        best = min(best, -len(used) + min(full_cost(graph, spent, required), partial))
    return best


def check_exception(parents):
    # The cone apex is i. Its two other singleton neighbors are x,y. The rim is a,b,c,d.
    names = ('x', 'y', 'a', 'b', 'c', 'd')
    edges = {frozenset(e) for e in combinations(names, 2)} - {frozenset('ab'), frozenset('cd')}
    p, q = sorted(set(parents))
    for b, v in zip(names[2:], parents):
        edges.add(frozenset((b, 'p' if v == p else 'q')))
    if parents[0] == parents[1]:
        matching = ('ap', 'bd', 'cq', 'xy')
        cover = set('abcd')
    else:
        matching = ('cp', 'dq', 'xb', 'ya')
        cover = set('xyab')
    matched = {frozenset(e) for e in matching}
    require(matched <= edges and len(set(''.join(matching))) == 8, 'exception matching')
    require(all(e & cover for e in edges - matched) and len(cover) <= len(matching),
            'exception cover')
    # Other link vertices, if present, are a detached triangle and its spokes remain unmarked.


def check_core():
    vertices = range(7)
    present = set(combinations(vertices, 2)) - {(3, 4), (5, 6)}
    triples = [(0, 1, 2), (0, 3, 5), (0, 4, 6), (1, 3, 6), (1, 4, 5)]
    selected = {(0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (3, 5), (3, 6), (4, 5), (4, 6)}
    used = [e for t in triples for e in combinations(t, 2)]
    require(len(used) == len(set(used)) and set(used) <= present, 'base packing')
    require(all(e in selected for e in used if e[0] >= 3), 'unmarked rim edges')
    for tri in combinations(vertices, 3):
        edges = set(combinations(tri, 2))
        require(not edges <= present or bool(edges & selected), 'base triangle cover')
    roles = [(sum(1 << b for b in TIPS if (i, b + 3) not in used),
              sum(1 << b for b in TIPS if (i, b + 3) not in selected)) for i in range(3)]
    require(len(selected) - 2 * len(triples) == -1, 'base deficit')
    return roles


def replay(bounded_spokes):
    roles = check_core()
    counts = Counter()
    exceptions = []
    for graph, parents in sites(bounded_spokes):
        costs = tuple(role_cost(graph, parents, *role) for role in roles)
        counts[sum(costs)] += 1
        if sum(costs) > 1:
            pages = set(parents)
            require(len(pages) == 2 and all(parents.count(p) == 2 and p != ABSENT for p in pages),
                    'unexpected exceptional rim')
            private_edges = [edge for j, edge in enumerate(EDGES) if graph >> j & 1]
            require(all(not (set(e) & pages) for e in private_edges)
                    and len(private_edges) in (0, 3), 'unexpected exceptional exterior graph')
            check_exception(parents)
            exceptions.append(dict(graph=graph, parents=list(parents), costs=list(costs)))
    return dict(types=sum(counts.values()), roles=roles,
                sum_histogram={str(k):v for k,v in sorted(counts.items())},
                exceptions=exceptions)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', type=Path)
    parser.add_argument('--bounded-spokes', action='store_true', help='check the smaller book-five domain')
    args = parser.parse_args()
    report = json.dumps(replay(args.bounded_spokes), indent=2) + '\n'
    if args.record:
        args.record.write_text(report)
    else:
        record = 'results.json' if args.bounded_spokes else 'local-hypotheses.json'
        require(report == (HERE/record).read_text(), 'recorded result')
    print(report, end='')
