"""Replay the reductions at a third center with all extra neighbors labelled."""
import gzip
from itertools import combinations, permutations
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
PAIR_MODULE = runpy.run_path(str(HERE / 'two-center' / 'verify.py'))
fixed_graph = PAIR_MODULE['graph']
sys.path.insert(0, str(HERE.parent / 'changing-centers'))
from verify import covered_domain, edges


def structural_reason(graph):
    neighbors = {}
    for a, b in graph:
        neighbors.setdefault(a, set()).add(b)
        neighbors.setdefault(b, set()).add(a)
    if any(len(nb) > 11 for nb in neighbors.values()):
        return 'degree'
    common = [(a, b, neighbors[a] & neighbors[b]) for a, b in graph]
    if any(len(c) > 5 for _, _, c in common):
        return 'book'
    five = [(c, edges(c) & graph) for _, _, c in common if len(c) == 5]
    if any(len(ce) > 6 for _, ce in five):
        return 'five'
    for c, ce in five:
        if len(ce) == 6 and sorted(sum(v in e for e in ce) for v in c) != [2, 2, 2, 3, 3]:
            return 'six-edge corollary'
    for _, _, c in common:
        for tip in c:
            q = c & neighbors[tip]
            if len(q) >= 4 and len(edges(q) & graph) >= 2:
                return 'triangle'
    return None


class Pivot:
    graph_from_sites = staticmethod(fixed_graph)
    structural_obstruction = staticmethod(structural_reason)

    def __init__(self, sites, vertex, extra_count):
        self.vertex = vertex
        self.fixed = self.graph_from_sites(sites)
        old = sorted(b if a == vertex else a for a, b in self.fixed if vertex in (a, b))
        if len(old) != 8 or vertex not in range(2, 7) or extra_count not in range(4):
            raise ValueError('invalid pivot or number of extra neighbors')
        extras = list(range(17, 17 + extra_count))
        self.fixed.update((vertex, v) for v in extras)
        self.neighbors = old + extras
        # The two original links fix every adjacency except private cross
        # edges. The only new vertices relevant to a star at the pivot are
        # its own previously unknown neighbors.
        optional = {(a, b) for a in old if 7 <= a <= 11 for b in old if b >= 12}
        optional.update((a, b) for a in old if a > 1 for b in extras)
        self.optional = sorted(optional | edges(extras))
        self.upper = self.fixed | set(self.optional)
        self.index = {e: i for i, e in enumerate(self.optional)}
        self.triangles = [edges(t) for t in combinations(range(17 + extra_count), 3)
                          if edges(t) <= self.upper]
        self.images = []
        for order in permutations(extras):
            perm = dict(zip(extras, order))
            self.images.append([self.index[tuple(sorted(perm.get(v, v) for v in e))]
                                for e in self.optional])

    def conditions(self, record):
        if record[0] == 'excluded':
            subgraph = set(map(tuple, record[1]))
            if not subgraph <= self.upper or not self.structural_obstruction(subgraph):
                raise ValueError('invalid structural witness')
            return subgraph - self.fixed, set()
        kind, packing, selection, claims = record
        if kind != 'packing':
            raise ValueError('unknown certificate type')
        selected = set(map(tuple, selection))
        if len(selected) != len(selection) or len(selected) > 2 * len(packing):
            raise ValueError('cover budget exceeded or duplicate selected edge')
        used = set()
        for tri in packing:
            d = edges(tri)
            if len(tri) != 3 or len(d) != 3 or len(set(tri)) != 3 or used & d:
                raise ValueError('packing collision')
            used.update(d)
        marks = used - selected
        if not marks:
            raise ValueError('empty mark set')
        present = used | selected
        star = {e for e in marks if e[0] < 2 or self.vertex in e}
        proofs = {tuple(e): [tuple(t) for t in ts] for e, ts in claims}
        if set(proofs) != marks - star:
            raise ValueError('saturated-mark list differs from the off-star marks')
        for e, pages in proofs.items():
            if len(pages) != 5 or len({frozenset(t) for t in pages}) != 5:
                raise ValueError('five distinct pages required')
            for t in pages:
                d = edges(t)
                if len(t) != 3 or len(set(t)) != 3 or e not in d or not d & selected:
                    raise ValueError('invalid or uncovered page on saturated mark')
                present.update(d)
        if not present <= self.upper:
            raise ValueError('certificate requires an unavailable edge')

        absent = set()
        for triangle in self.triangles:
            if triangle.isdisjoint(star) or triangle & selected:
                continue
            optional = triangle - self.fixed
            if len(optional) != 1:
                raise ValueError('unhit triangle with no unique optional edge')
            absent.update(optional)
        if absent & present:
            raise ValueError('inconsistent certificate conditions')
        return present - self.fixed, absent

    def boxes(self, record):
        required, forbidden = self.conditions(record)
        a = [self.index[e] for e in required]
        b = [self.index[e] for e in forbidden]
        return {(sum(1 << p[j] for j in a), sum(1 << p[j] for j in b)) for p in self.images}


def check_pair(index, sites, stream, pivot_type=Pivot):
    vertex = json.loads(next(stream))['pivot']
    total = conditions = witnesses = 0
    for k in range(4):
        count = int(next(stream))
        if count <= 0:
            raise ValueError('empty chamber')
        pivot = pivot_type(sites, vertex, k)
        boxes = set()
        for _ in range(count):
            boxes.update(pivot.boxes(json.loads(next(stream))))
        try:
            total += covered_domain(pivot.fixed, pivot.optional, pivot.neighbors, boxes)
        except ValueError as error:
            raise ValueError(f'case {index}, pivot {vertex}, extra neighbors {k}: {error}') from error
        conditions += len(boxes)
        witnesses += count
    if stream.readline():
        raise ValueError('trailing records')
    return dict(assignments=total, boxes=conditions, witnesses=witnesses)


def check_all(pairs, remaining):
    totals = dict(assignments=0, boxes=0, witnesses=0)
    for index in sorted(remaining):
        with gzip.open(HERE / 'certificates' / f'pivot-{index:04}.jsonl.gz', 'rt') as stream:
            counts = check_pair(index, pairs[index], stream)
        print(f'case {index}: {counts}', flush=True)
        for key in totals:
            totals[key] += counts[key]
    return totals
