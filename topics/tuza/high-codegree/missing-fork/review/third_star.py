"""Independent review of leftover pair orbits and exact third-star certificates."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations


def pair(a, b):
    return tuple(sorted((a, b)))


def edges(vertices):
    return set(combinations(sorted(vertices), 2))


core = edges(range(7)) - {(2, 3), (2, 4), (2, 5), (5, 6)}
slots = tuple(range(5))
private_edges = tuple(combinations(slots, 2))


def side(row, center):
    mask, *parents = row
    local = {e for j, e in enumerate(private_edges) if mask & (1 << j)}
    contacts = {(tip, parent) for tip, parents_mask in enumerate(parents, 2)
                for parent in slots if parents_mask & (1 << parent)}
    active = {p for e in local for p in e} | {p for _, p in contacts}
    to_vertex = lambda pos: 7 + 5 * center + pos
    return {(center, to_vertex(p)) for p in active} | {
        (to_vertex(a), to_vertex(b)) for a, b in local} | {
        (b, to_vertex(p)) for b, p in contacts}


@cache
def orbit_side(row, swap):
    mask, *fields = row
    if swap:
        fields[1], fields[2] = fields[2], fields[1]
    local = {e for j, e in enumerate(private_edges) if mask & (1 << j)}
    # A vertex records its five incidence flags, in order. Minimize the ordered
    # vertex labels followed by private adjacency; this canonical form differs
    # from the producer's private graph-mask-first canonicalization.
    incidence = [sum((bool(b & (1 << j))) << i for i, b in enumerate(fields)) for j in slots]
    return min(tuple(incidence[v] for v in perm) + tuple(
        pair(perm[a], perm[b]) in local for a, b in private_edges) for perm in permutations(slots))


def orbit(left, right, relative_swap=False):
    return min(tuple(sorted([orbit_side(left, g), orbit_side(right, g ^ relative_swap)])) for g in (0, 1))


def neighbors(graph, v):
    return {b if a == v else a for a, b in graph if v in (a, b)}


def classify(graph):
    vertices = {v for e in graph for v in e}
    adjacency = {v: neighbors(graph, v) for v in vertices}
    if any(len(ns) > 11 for ns in adjacency.values()):
        return 'degree'
    common = {e: adjacency[e[0]] & adjacency[e[1]] for e in graph}
    if any(len(ns) > 5 for ns in common.values()):
        return 'book'
    if any(len(ns) == 5 and len(edges(ns) & graph) >= 7 for ns in common.values()):
        return 'five'
    for e, ns in common.items():
        for third in ns:
            if third <= max(e):
                continue
            intersection = ns & adjacency[third]
            if any(len(edges(four) & graph) >= 2 for four in combinations(intersection, 4)):
                return 'triangle'
    return 'live'


def check_orbits(records, retained, live):
    types = {}
    rows = set()
    stats = Counter()
    for line in records:
        left, right, flip = map(int, line.split())
        assert 0 <= left < len(retained) and 0 <= right < len(retained) and flip in (0, 1)
        assert (left, right, flip) not in rows
        rows.add((left, right, flip))
        first, second = retained[left], retained[right]
        key = orbit(first, second, flip)
        if flip:
            m, a, b, c, d, f = second
            second = (m, a, c, b, d, f)
        reason = classify(core | side(first, 0) | side(second, 1))
        assert types.setdefault(key, reason) == reason
        stats[reason] += 1
    live_keys = {orbit(*map(tuple, shape)) for shape in live}
    assert {k for k, r in types.items() if r == 'live'} == live_keys and len(live) == len(live_keys)
    assert len(rows) == 1057 and len(types) == 269 and len(live) == 23
    aut = {p for p in permutations(range(2, 7)) if {pair(p[a-2], p[b-2])
           for a,b in edges(range(2,7))-core} == edges(range(2,7))-core}
    assert aut == {(2,3,4,5,6), (2,4,3,5,6)}
    return {'rows': len(rows), 'orbits': len(types), 'rows_by_reason': dict(stats),
            'orbits_by_reason': dict(Counter(types.values()))}


def read_star(shape, extra):
    base = core | side(shape[0], 0) | side(shape[1], 1)
    assert len(neighbors(base, 0)) == len(neighbors(base, 1)) == 11
    first = [neighbors(base, c) for c in (0, 1)]
    assert first[0] & first[1] == set(range(2, 7))
    assert len(neighbors(base, 2)) == 9
    # Optional edges come from the pivot link excluding pairs already decided by
    # either of the original closed neighborhoods. Among new vertices the only
    # forced nonedges are the two original-center contacts.
    base |= {(2, 17 + j) for j in range(extra)}
    pivot_link = edges(neighbors(base, 2))
    decided = set().union(*(edges(ns | {c}) for c, ns in enumerate(first)))
    decided |= {pair(c, v) for c in (0, 1) for v in range(17, 17 + extra)}
    options = sorted(pivot_link - decided - base)
    assert len(options) == (9,16,24)[extra]
    return base, options


class Chamber:
    def __init__(self, base, options):
        self.base = base
        self.options = options
        self.upper = base | set(options)
        self.indices = {e: 1 << i for i, e in enumerate(options)}
        # Each permitted mark lies in an exposed star. Use the entire upper
        # graph, including all optional edges, when finding third vertices.
        self.rims = {}
        self.saturated_stars = 0
        for a,b in base:
            forced = neighbors(base, a) & neighbors(base, b)
            if a not in (0, 1, 2):
                continue
            third = neighbors(self.upper, a) & neighbors(self.upper, b)
            if len(forced) == 5:
                # This reports a property of the supplied inputs. Coverage uses
                # the same complete upper graph regardless of the forced count.
                self.saturated_stars += 1
                assert third == forced
            self.rims[a, b] = [edges((a, b, c)) for c in third]

    def infer(self, record):
        base, upper = self.base, self.upper
        if 'impossible' in record:
            witness = {tuple(e) for e in record['impossible']}
            assert witness <= upper
            assert classify(frozenset(witness)) != 'live'
            return sum(self.indices[e] for e in witness-base), 0, 0
        if 'selected' in record:
            record = {'S': record['packing'], 'X': record['selected']}
        packed = [tuple(t) for t in record['S']]
        assert all(t == tuple(sorted(set(t))) and len(t)==3 for t in packed)
        spent = set().union(*(edges(t) for t in packed))
        chosen = {tuple(e) for e in record['X']}
        assert len(spent) == 3 * len(packed) and len(chosen) <= 2 * len(packed)
        assert spent | chosen <= upper
        marks = spent - chosen
        assert marks and marks <= self.rims.keys()
        zeros = set()
        for mark in marks:
            for tri in self.rims[mark]:
                if chosen.isdisjoint(tri):
                    unknown = tri - base
                    assert len(unknown)==1
                    zeros.update(unknown)
        ones = (spent | chosen) - base
        assert ones.isdisjoint(zeros)
        return sum(self.indices[e] for e in ones), sum(self.indices[e] for e in zeros), sum(min(e)>2 for e in marks)


def subsets(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub-1)&mask
    yield 0


def check_boxes(chamber, records):
    # Transpose the truth table into 2^k rows of bit vectors. Construct degree
    # constraints from the link itself, independently of the generating program.
    tallies = Counter()
    boxes = set()
    for record in records:
        a,b,other = chamber.infer(record)
        boxes.add((a,b))
        tallies['impossible' if 'impossible' in record else 'packing'] += 1
        tallies['saturated_offstar_marks'] += other
    n = len(chamber.options)
    k = n//2
    lm,hm = (1<<k)-1, (1<<(n-k))-1
    rows = [0]*(hm+1)
    # low assignment masks are generated by doubling a bit set for each free bit.
    @cache
    def cube(ones, zeros):
        word = 1<<ones
        free = lm ^ (ones | zeros)
        while free:
            bit = free & -free
            word |= word << bit
            free ^= bit
        return word
    for ones,zeros in boxes:
        low = cube(ones & lm, zeros & lm)
        h = ones >> k
        for s in subsets(hm ^ (h | (zeros >> k))):
            rows[h|s] |= low
    pivot = neighbors(chamber.base, 2)
    degree=[]
    for v in pivot:
        d0 = len(neighbors(chamber.base, v)&pivot)
        opt = sum(chamber.indices[e] for e in chamber.options if v in e)
        low = [0]*(k+1)
        for m in range(lm+1):
            low[(m & opt).bit_count()] |= 1<<m
        acceptable = [sum(low[i] for i in range(len(low)) if 2<=i+j+d0<=5) for j in range(n-k+1)]
        degree.append((opt >> k, acceptable))
    total = 0
    for h,hit in enumerate(rows):
        admitted = (1<<(lm+1))-1
        for relevant,inc in degree:
            admitted &= inc[(h&relevant).bit_count()]
        if admitted & ~hit:
            bad = admitted & ~hit
            mask = (h<<k) + (bad&-bad).bit_length()-1
            raise ValueError(f'{mask=} is uncovered')
        total += admitted.bit_count()
    return dict(tallies, boxes=len(boxes), assignments=total, saturated_star_edges=chamber.saturated_stars)
