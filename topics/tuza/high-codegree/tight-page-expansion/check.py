"""Verify the page-incidence cut inequality with integer weights on matched endpoints."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import runpy
import sys

HERE = Path(__file__).resolve().parent
DIAMONDS = HERE.parent / 'four-clique-diamonds'
MATCHING = HERE.parent / 'tight-edge-matching'
link = runpy.run_path(str(DIAMONDS / 'check.py'))['tight_link']


def freeze(node):
    return tuple(map(freeze, node)) if isinstance(node, list) else node


weights = {freeze(key): value for key, value in json.loads((HERE / 'weights.json').read_text())}
if len(weights) != 92 or any(type(w) is not int or not 0 <= w <= 36 for w in weights.values()):
    raise ValueError('invalid potential')


def saturated_weights(name, ceiling, support):
    data = json.loads((HERE / name).read_text())
    vector = data['weights']
    if len(vector) != len(weights) or data['scale'] != ceiling:
        raise ValueError('invalid dimensions for saturated potential')
    table = dict(zip(sorted(weights), vector))
    for (common, sides), value in table.items():
        if type(value) is not int or not 0 <= value <= ceiling:
            raise ValueError('invalid integer in saturated potential')
        if value and any(side[0] != 4 - common for side in sides):
            raise ValueError('positive weight on an unsaturated spoke')
    if sum(v > 0 for v in vector) != support or max(vector) != ceiling:
        raise ValueError('incorrect saturated family')
    return table


TABLES = (weights, saturated_weights('saturated-fifteen.json', 6, 15),
          saturated_weights('saturated-twenty-four.json', 8, 24))


@cache
def neighbors(site):
    graph = [set() for _ in range(11)]
    for a, b in link(site):
        graph[a].add(b)
        graph[b].add(a)
    return graph


def side(graph, private, common_order):
    """Canonicalize a private set with the common neighbors held in a specified order."""
    def encode(order):
        internal = sum(1 << i for i, (a, b) in enumerate(combinations(order, 2)) if b in graph[a])
        contacts = tuple(sum(1 << i for i, a in enumerate(order) if c in graph[a]) for c in common_order)
        return internal, contacts
    return len(private), min(encode(order) for order in permutations(private))


@cache
def outgoing_sides(site, page):
    g = neighbors(site)
    common = g[0] & g[page]
    private = g[page] - common - {0}
    return {order: side(g, private, order) for order in permutations(common)}


def outgoing(left, right, page, table):
    a = outgoing_sides(left, page)
    b = outgoing_sides(right, page)
    if a.keys() != b.keys():
        raise ValueError('inconsistent common rim')
    key = min((len(order), tuple(sorted((a[order], b[order])))) for order in a)
    return table[key]


def incoming_weight(graph, a, b, table):
    common = graph[a] & graph[b]
    if len(common) not in (2, 3) or any(graph[c] & common for c in common):
        return 0
    left = graph[a] - common - {b}
    right = graph[b] - common - {a}
    if max(len(left), len(right)) > 4 - len(common):
        return 0
    key = min((len(common), tuple(sorted((side(graph, left, o), side(graph, right, o)))))
              for o in permutations(common))
    return table.get(key, 0)


def matching_weights_for(site, table_weights):
    """Maximum incoming weight for each exact subset of the five shared vertices used."""
    g = neighbors(site)
    table = {0: 0}
    for a, b in sorted(link(site)):
        if a == 0 or b <= 5:
            continue
        weight = incoming_weight(g, a, b, table_weights)
        if not weight:
            continue
        edge = 1 << a | 1 << b
        for used, val in list(table.items()):
            if used & edge == 0:
                table[used | edge] = max(table.get(used | edge, 0), val + weight)
    shared = {}
    for used, val in table.items():
        mask = (used >> 1) & 31
        shared[mask] = max(shared.get(mask, 0), val)
    return shared


@cache
def matching_weights(site, index):
    return matching_weights_for(site, TABLES[index])


@cache
def eligible(site):
    g = neighbors(site)
    if not all(g):
        return False
    for a in range(1, 11):
        if sum(b in g[c] for b, c in combinations(g[a], 2)) >= 6:
            return False
    return True


def verify(rows):
    exceptions = {i: pair for i, pair, _, _ in
                  json.loads((DIAMONDS / 'certificates/tight-exclusions.json').read_text())}
    histograms = [Counter() for _ in TABLES]
    domain = set()
    used_exceptions = set()
    for i, pair in enumerate(rows):
        a, b = map(tuple, pair)
        if not (eligible(a) and eligible(b)):
            continue
        if i in exceptions:
            if list(map(list, pair)) != exceptions[i]:
                raise ValueError('incorrect predecessor exception')
            used_exceptions.add(i)
            continue
        domain.update((a,b))
        for index, table in enumerate(TABLES):
            demand = sum(outgoing(a, b, j, table) for j in range(1, 6))
            maximum = max(s+t for m, s in matching_weights(a, index).items()
                          for k, t in matching_weights(b, index).items() if not m & k)
            histograms[index][demand - maximum] += 1
    print(f'{len(rows)} starting pairs, {len(domain)} endpoint links')
    if set(exceptions) != used_exceptions or len(rows) != 100119 or len(domain) != 10479:
        raise ValueError('wrong endpoint domain')
    for hist, expected, ties in zip(histograms, (36, 1, 4), (122, 35, 69)):
        print(f'{sum(hist.values())} pairs; minimum surplus {min(hist)} at {hist[min(hist)]} pairs')
        if sum(hist.values()) != 98317 or min(hist) != expected or hist[expected] != ties:
            raise ValueError('page-transfer check failed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--survivors', type=Path, help='use a previously regenerated matching catalogue')
    parser.add_argument('--save-catalogue', type=Path, help='write the regenerated catalogue for a second verifier')
    args = parser.parse_args()
    if args.survivors:
        verify(json.loads(args.survivors.read_text()))
        return
    sys.path.insert(0, str(MATCHING / 'review'))
    sys.path.insert(0, str(HERE.parent / 'missing-fork'))
    from catalogue import MISSING, check
    from replay import compare_sites
    def consume(rows):
        verify(rows)
        if args.save_catalogue:
            args.save_catalogue.write_text(json.dumps(rows, separators=(',', ':')) + '\n')
    with TemporaryDirectory(prefix='tuza-page-cut-') as folder:
        tmp = Path(folder)
        _, _, exceptions = compare_sites('c++', tmp, 'k23', sorted(MISSING),
                                         MATCHING / 'certificates/core-templates.txt.gz')
        check(tmp / 'sites.txt', exceptions, None, inspect_survivors=consume)


if __name__ == '__main__':
    main()
