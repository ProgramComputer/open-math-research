"""Independent reconstruction and classification of exceptional ordered pairs."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from pathlib import Path
import argparse
import json


RIM = tuple(range(5))
RIM_EDGES = tuple(combinations(RIM, 2))
MISSING = {(0, 1), (0, 2), (1, 2), (3, 4)}
PARTS = ({0, 1, 2}, {3, 4})
GROUP = [p for p in permutations(RIM) if all({p[k] for k in part} == part for part in PARTS)]
COMPOSITIONS = [[GROUP.index(tuple(h[k] for k in g)) for g in GROUP] for h in GROUP]
assert len(GROUP) == 12


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def edge_image(p, edge):
    a, b = edge
    return tuple(sorted((p[a], p[b])))


SLOT_ACTIONS = []
for perm in permutations(RIM):
    order = [RIM_EDGES.index(edge_image(perm, edge)) for edge in RIM_EDGES]
    masks = [sum(1 << perm[v] for v in vertices(m)) for m in range(32)]
    SLOT_ACTIONS.append((order, masks))


@cache
def minimizers(mask):
    actions = [(sum(1 << order[i] for i in vertices(mask)), masks) for order, masks in SLOT_ACTIONS]
    smallest = min(g for g, _ in actions)
    return smallest, [masks for g, masks in actions if g == smallest]


def oriented(row):
    mask, *parent = row
    canonical, actions = minimizers(mask)
    return [
        (canonical,) + min(tuple(action[parent[i]] for i in p) for action in actions)
        for p in GROUP
    ]


def known_graph(pair):
    """Adjacency rows of the forced graph. Edges on either center's link are exact."""
    adj = [0] * 17

    def join(a, b):
        adj[a] |= 1 << b
        adj[b] |= 1 << a

    join(0, 1)
    for a in RIM:
        join(0, 2 + a)
        join(1, 2 + a)
    for i, j in set(RIM_EDGES) - MISSING:
        join(2 + i, 2 + j)
    for center, (private, *contacts) in enumerate(pair):
        start = 7 + 5 * center
        for e in vertices(private):
            u, v = RIM_EDGES[e]
            join(start + u, start + v)
        for i, contact in enumerate(contacts):
            for v in vertices(contact):
                join(start + v, 2 + i)
        for v in range(start, start + 5):
            if adj[v]:
                join(center, v)
    return adj


def induced_degrees(adj, subset):
    return sorted((adj[w] & subset).bit_count() for w in vertices(subset))


def adjacent_spokes(adj):
    # Count K4s in the complete center link, even if the opposite endpoint
    # is private or has fewer than five common neighbors.
    result = []
    for c in (0, 1):
        for z in vertices(adj[c] & ~3):
            common = adj[c] & adj[z]
            if sum(induced_degrees(adj, common)) == 12:
                result.append((c, z))
    return result


def reason(adj):
    if max(x.bit_count() for x in adj) > 11:
        return 'degree'
    edges = [(a, b, nbr & adj[b]) for a, nbr in enumerate(adj)
             for b in vertices(nbr) if a < b]
    if any(C.bit_count() > 5 for a, b, C in edges):
        return 'book'
    for a, b, C in edges:
        if C.bit_count() == 5:
            deg = induced_degrees(adj, C)
            if sum(deg) > 12:
                return 'seven_edges'
            if sum(deg) == 12 and deg != [2, 2, 2, 3, 3]:
                return 'six_edge_degree'
    for a, b, C in edges:
        for d in vertices(C):
            S = C & adj[d]
            if S.bit_count() >= 4 and sum(induced_degrees(adj, S)) >= 4:
                return 'triangle'
    return 'live'


def split_pairs(live):
    out = []
    stats, degrees, isolated_degrees = Counter(), Counter(), Counter()
    for i, pair in enumerate(live):
        adj = known_graph(pair)
        spokes = adjacent_spokes(adj)
        stats[len(spokes)] += 1
        endpoint_degrees = '-'.join(map(str, sorted((adj[0].bit_count(), adj[1].bit_count()))))
        degrees[endpoint_degrees] += 1
        if spokes:
            out.append((i, pair, spokes))
        else:
            isolated_degrees[endpoint_degrees] += 1
    return stats, out, degrees, isolated_degrees


def check(sites, path, reference, *, inspect_survivors=None):
    retained = [tuple(map(int, line.split())) for line in sites.open()]
    classes = {}
    by_site = {}
    ordered = set()
    for line in path.open():
        i, j, h = map(int, line.split())
        assert 0 <= min(i, j) and max(i, j) < len(retained) and 0 <= h < len(GROUP)
        for k in (i, j):
            if k not in by_site:
                by_site[k] = oriented(retained[k])
        A, B = by_site[i], by_site[j]
        # h sends a left-frame tip coordinate into the right table's coordinate.
        # A and B then receive the same additional change of global tip frame.
        pair = min(tuple(sorted((A[g], B[t]))) for g, t in enumerate(COMPOSITIONS[h]))
        assert (i, j, h) not in ordered
        ordered.add((i, j, h))
        classes[pair] = classes.get(pair, 0) + 1
    print('ordered', len(ordered), 'canonical', len(classes), flush=True)
    counts, rowcounts, live = Counter(), Counter(), []
    for pair, weight in classes.items():
        why = reason(known_graph(pair))
        counts[why] += 1
        rowcounts[why] += weight
        if why == 'live':
            live.append(pair)
    live.sort()
    if inspect_survivors is not None:
        inspect_survivors(live)
    if reference:
        expected = [tuple(map(tuple, pair)) for pair in json.loads(reference.read_text())]
        assert live == expected
    split, adjacent, degrees, isolated_degrees = split_pairs(live)
    data = {'sites': len(retained), 'ordered': len(ordered), 'canonical': len(classes),
            'canonical_outcomes': counts, 'ordered_outcomes': rowcounts,
            'number_of_additional_tight_spokes': split, 'adjacent': len(adjacent),
            'endpoint_degrees': degrees, 'isolated_endpoint_degrees': isolated_degrees}
    return data, adjacent


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('sites', type=Path)
    ap.add_argument('exceptions', type=Path)
    ap.add_argument('--compare-survivors', type=Path)
    ap.add_argument('--adjacent-keys', type=Path)
    ap.add_argument('--counts', type=Path)
    args = ap.parse_args()
    if not __debug__:
        ap.error('enable assertions')
    data, adjacent = check(args.sites, args.exceptions, args.compare_survivors)
    print(json.dumps(data, sort_keys=True), flush=True)
    if args.counts:
        args.counts.write_text(json.dumps(data, indent=2) + '\n')
    if args.adjacent_keys:
        args.adjacent_keys.write_text(json.dumps(adjacent, separators=(',', ':')) + '\n')
