"""Independent expanded global-transfer and cyclic-averaging audit.

Numerical domain completeness and the four exceptional local reductions are
separate prerequisites. The frozen exercise sites contain no price verdicts.
"""
import argparse
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations, permutations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PAIRS = list(combinations(range(5), 2))
SITE_TRIANGLES = [(t, sum(1 << PAIRS.index(e) for e in combinations(t, 2)))
                  for t in combinations(range(5), 3)]
TOUCH = [sum(1 << i for i, e in enumerate(PAIRS) if any(q >> v & 1 for v in e))
         for q in range(32)]
CORE = set(combinations(range(7), 2)) - {(3, 4), (5, 6)}
PACKING = [(0, 1, 2), (0, 3, 5), (0, 4, 6), (1, 3, 6), (1, 4, 5)]
SELECTION = {(0, 3), (0, 4), (0, 5), (0, 6), (1, 2),
             (3, 5), (3, 6), (4, 5), (4, 6)}
ROLES = [(0, 0), (0, 15), (15, 15)]


@cache
def matchings(graph):
    result = [(0, 0)]
    for i, (a, b) in enumerate(PAIRS):
        if graph >> i & 1:
            endpoints = (1 << a) | (1 << b)
            result += [(edges | (1 << i), occupied | endpoints)
                       for edges, occupied in tuple(result) if not occupied & endpoints]
    return result


@cache
def triangle_cover(graph, selected):
    mandatory = graph & ~TOUCH[selected]
    if not mandatory:
        return 0, ()
    edge = mandatory & -mandatory
    best = 99, ()
    for vertices, triangle in SITE_TRIANGLES:
        if triangle & edge and triangle & graph == triangle:
            cost, rest = triangle_cover(graph ^ triangle, selected)
            if 1 + cost < best[0]:
                best = 1 + cost, (vertices,) + rest
    return best


@cache
def full_table(graph):
    table = [(99, None)] * 1024
    for selected in range(32):
        for matching, occupied in matchings(graph):
            count, triangles = triangle_cover(graph ^ matching, selected)
            if count == 99:
                continue
            state = 32 * occupied + selected
            cost = count + selected.bit_count() - matching.bit_count()
            if cost < table[state][0]:
                table[state] = cost, (matching, selected, triangles)
    for bit in (1, 2, 4, 8, 16):
        for free in range(32):
            for required in range(32):
                state = free * 32 + required
                sources = []
                if free & bit:
                    sources.append((free ^ bit) * 32 + required)
                if not required & bit:
                    sources.append(free * 32 + (required ^ bit))
                for source in sources:
                    if table[source][0] < table[state][0]:
                        table[state] = table[source]
    return table


def partial_matching(graph, available):
    return max((edges for edges, occupied in matchings(graph) if not occupied & ~available),
               key=int.bit_count)


@cache
def recipe(graph, parents, role):
    free_tips, unselected_tips = ROLES[role]
    best = None
    chosen = free_tips
    while True:
        contacts = [parents[b] for b in range(4) if chosen >> b & 1]
        if 5 not in contacts and len(set(contacts)) == len(contacts):
            spent = sum(1 << p for p in contacts)
            required = 0
            for b in range(4):
                if (unselected_tips & ~chosen) >> b & 1 and parents[b] != 5:
                    required |= 1 << parents[b]
            full_cost, witness = full_table(graph)[(31 ^ spent)*32+required]
            matching, selected, triangles = witness
            full = dict(cost=full_cost-chosen.bit_count(), full=True, chosen=chosen,
                        matching=matching, selected=selected, triangles=triangles)
            partial = partial_matching(graph, required & ~spent)
            unmarked = dict(cost=(spent | required).bit_count()-partial.bit_count()-chosen.bit_count(),
                            full=False, chosen=chosen, matching=partial,
                            selected=spent | required, triangles=())
            for option in (unmarked, full):
                if best is None or option["cost"] < best["cost"]:
                    best = option
        if not chosen:
            break
        chosen = (chosen-1) & free_tips
    assert best is not None
    return best


def remap_core_vertex(v, cycle):
    return (v+cycle) % 3 if v < 3 else v


def ambient_join(sites, cycle, expected_budget=None):
    def pair(a, b):
        return tuple(sorted((a, b)))

    def exterior(center, position):
        return 7+5*center+position

    graph = set(CORE)
    packed = [tuple(sorted(remap_core_vertex(v, cycle) for v in t)) for t in PACKING]
    selected = {pair(remap_core_vertex(a, cycle), remap_core_vertex(b, cycle)) for a, b in SELECTION}
    marked = {edge for edge in CORE if edge[0] < 3}
    contributions, choices = [], []
    for center, (mask, parents) in enumerate(sites):
        role = (center-cycle) % 3
        option = recipe(mask, tuple(parents), role)
        contributions.append(option["cost"])
        choices.append("full" if option["full"] else "partial")
        graph |= {(center, exterior(center, p)) for p in range(5)}
        graph |= {pair(exterior(center, a), exterior(center, b))
                  for bit, (a, b) in enumerate(PAIRS) if mask >> bit & 1}
        graph |= {pair(3+b, exterior(center, p)) for b, p in enumerate(parents) if p != 5}
        if option["full"]:
            marked |= {(center, exterior(center, p)) for p in range(5)}
        for b in range(4):
            if option["chosen"] >> b & 1:
                p = parents[b]
                packed.append((center, 3+b, exterior(center, p)))
                selected.add((3+b, exterior(center, p)))
        for triangle in option["triangles"]:
            t = tuple(exterior(center, p) for p in triangle)
            packed.append(t)
            selected |= set(combinations(t, 2))
        for bit, (a, b) in enumerate(PAIRS):
            if option["matching"] >> bit & 1:
                packed.append((center, exterior(center, a), exterior(center, b)))
                selected.add((exterior(center, a), exterior(center, b)))
        selected |= {(center, exterior(center, p)) for p in range(5) if option["selected"] >> p & 1}
    # Every cross-site edge is invisible to the exact singleton neighborhoods.
    # Add them all, even though unrelated exterior degrees/books can increase.
    for a, b in combinations(range(3), 2):
        graph |= {(exterior(a, p), exterior(b, q)) for p in range(5) for q in range(5)}
    spent = set()
    for triangle in packed:
        boundary = set(combinations(sorted(triangle), 2))
        assert boundary <= graph and not spent & boundary
        spent |= boundary
    assert marked <= graph and selected <= graph and marked
    assert spent-marked <= selected
    adjacency = [set() for _ in range(22)]
    for a, b in graph:
        adjacency[a].add(b)
        adjacency[b].add(a)
    for a, b in marked:
        for c in adjacency[a] & adjacency[b]:
            assert {pair(a, b), pair(a, c), pair(b, c)} & selected
    actual = len(selected)-2*len(packed)
    assert actual == -1+sum(contributions)
    if expected_budget is not None:
        assert actual == expected_budget
    assert all(len(adjacency[root]) == 11 for root in range(3))
    assert all(len(adjacency[a] & adjacency[b]) == 5 for a, b in combinations(range(3), 2))
    assert all(len(adjacency[root] & adjacency[v]) <= 5
               for root in range(3) for v in adjacency[root] if v < 7)
    return actual, choices


def kernel():
    spent = set()
    for triangle in PACKING:
        boundary = set(combinations(triangle, 2))
        assert boundary <= CORE and not boundary & spent
        spent |= boundary
    marked_core = {edge for edge in CORE if edge[0] < 3}
    assert spent-marked_core <= SELECTION
    assert len(SELECTION)-2*len(PACKING) == -1
    for triangle in combinations(range(7), 3):
        boundary = set(combinations(triangle, 2))
        if boundary <= CORE:
            assert boundary & SELECTION
    for center in range(3):
        free = sum(1 << b for b in range(4) if (center, 3+b) not in spent)
        unselected = sum(1 << b for b in range(4) if (center, 3+b) not in SELECTION)
        assert (free, unselected) == ROLES[center]
    counts = Counter((i, (i-cycle) % 3) for cycle in range(3) for i in range(3))
    assert counts == Counter({(i, role): 1 for i in range(3) for role in range(3)})
    # Verify all block automorphisms on the tips preserve the constant role masks.
    opposite = {(0, 1), (2, 3)}
    symmetries = [p for p in permutations(range(4))
                  if {tuple(sorted((p[a], p[b]))) for a, b in opposite} == opposite]
    assert len(symmetries) == 8
    for p in symmetries:
        for free, unselected in ROLES:
            image = lambda mask: sum(1 << p[v] for v in range(4) if mask >> v & 1)
            assert (image(free), image(unselected)) == (free, unselected)
    # Saturation obstructions: neither forbidden kind of contact can occur.
    sing_common = len(({v for v in range(7) if v != 0}) & ({v for v in range(7) if v != 1}))
    assert sing_common == 5 and sing_common+1 == 6
    tip_common = {v for v in range(7) if (0, v) in CORE or (v, 0) in CORE}
    tip_common &= {v for v in range(7) if (3, v) in CORE or (v, 3) in CORE}
    assert len(tip_common) == 4 and len(tip_common)+2 == 6
    common_graphs = []
    for mask in range(1024):
        if mask.bit_count() < 8:
            continue
        edges = {e for bit, e in enumerate(PAIRS) if mask >> bit & 1}
        if any(set(combinations(vertices, 2)) <= edges for vertices in combinations(range(5), 4)):
            continue
        missing = set(PAIRS)-edges
        assert len(edges) == 8 and len(missing) == 2 and len(set().union(*map(set, missing))) == 4
        common_graphs.append(mask)
    assert len(common_graphs) == 15
    return dict(cyclic_assignments=3, local_cost_coefficients=dict((str(key), count) for key, count in counts.items()),
                constant_sum=-3, tip_symmetries=8,
                singleton_pair_core_codegree=5, singleton_tip_core_codegree=4,
                labelled_eight_edge_K4_free_common_graphs=len(common_graphs))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sites", type=Path, default=HERE/"exercise-sites.json")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    data = json.loads(args.sites.read_text())
    sites = [(int(mask), tuple(parents)) for mask, parents in data]
    assert len(sites) == len(set(sites)) == 1295
    for mask, parents in sites:
        assert 0 <= mask < 1024 and len(parents) == 4 and all(0 <= p <= 5 for p in parents)
        for v in range(5):
            degree = sum(v in edge for bit, edge in enumerate(PAIRS) if mask >> bit & 1)
            codegree = degree + parents.count(v)
            assert codegree == 0 or 2 <= codegree <= 5
    algebra = kernel()
    assert len(PACKING) == 5 and len(SELECTION) == 9
    empty = (0, (5, 5, 5, 5))
    histogram, choices = Counter(), Counter()
    unit_checks = diagonal_checks = mixed_checks = 0
    good, exceptional = [], []
    for site in sites:
        costs = tuple(recipe(*site, role)["cost"] for role in range(3))
        histogram[sum(costs)] += 1
        (good if sum(costs) <= 1 else exceptional).append(site)
        for role in range(3):
            _, used = ambient_join((site, empty, empty), (-role) % 3, -1+costs[role])
            choices.update(used)
            unit_checks += 1
        total, used = ambient_join((site, site, site), 0, -1+sum(costs))
        assert total <= 0 or sum(costs) > 1
        choices.update(used)
        diagonal_checks += 1
    for i in range(len(good)):
        trio = tuple(good[(i+j) % len(good)] for j in range(3))
        deficits = [-1+sum(recipe(*site, (center-cycle) % 3)["cost"]
                          for center, site in enumerate(trio)) for cycle in range(3)]
        cycle = min(range(3), key=deficits.__getitem__)
        assert min(deficits) <= 0
        total, used = ambient_join(trio, cycle, deficits[cycle])
        assert total <= 0
        choices.update(used)
        mixed_checks += 1
    # Outside the older bounded numerical domain: this root-exterior edge
    # has four private and four tip common neighbors. Only block-edge caps
    # are required by the analytic theorem and the ambient transfer.
    broader_site = (1023, (0, 0, 0, 0))
    assert sum(0 in edge for edge in PAIRS) + broader_site[1].count(0) == 8
    broader_costs = [recipe(*broader_site, role)["cost"] for role in range(3)]
    assert broader_costs == [0, 1, 0]
    broader_deficit, _ = ambient_join((broader_site,)*3, 0, 0)
    result = dict(verdict="pass", scope="global transfer and averaging; analytic local lemma audited separately",
                  bounded_exercise_domain="exterior spoke codegree zero or between2and5; numerical completeness checked separately",
                  paper_scope="only three center degrees<=11 and fifteen center-incident block codegrees<=5",
                  exercise_sites=len(sites), role_sum_histogram=dict(sorted(histogram.items())),
                  conditional_exceptions=exceptional, single_role_ambient_checks=unit_checks,
                  same_site_global_checks=diagonal_checks, mixed_site_global_reductions=mixed_checks,
                  completion_counts=dict(choices), kernel=algebra,
                  invisible_cross_site_edges_per_model=75,
                  stronger_scope_probe=dict(private_graph="K5", all_tips_share_parent=0,
                                             parent_spoke_codegree=8, costs=broader_costs,
                                             global_deficit=broader_deficit),
                  input_sha256=sha256(args.sites.read_bytes()).hexdigest(),
                  source_sha256=sha256(Path(__file__).read_bytes()).hexdigest())
    if args.output:
        args.output.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
