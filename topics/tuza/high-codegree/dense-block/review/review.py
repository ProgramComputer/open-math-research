"""Independent standard-library census and certificate audit of dense blocks.

No producer code, graph generator, optimization solver, or graph library is
imported. Missing-graph classes are regenerated as multisets of connected
components with at most five edges, canonically labelled by degree partitions.
"""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
COMPLETE = set(combinations(range(12), 2))


def component_key(vertices, edges):
    vertices = tuple(vertices)
    adjacency = {v: set() for v in vertices}
    for a, b in edges:
        adjacency[a].add(b)
        adjacency[b].add(a)
    groups = {}
    for v in vertices:
        groups.setdefault(len(adjacency[v]), []).append(v)
    ordered = [groups[d] for d in sorted(groups)]
    minimum = None
    for arrangement in product(*(permutations(group) for group in ordered)):
        labels = [v for group in arrangement for v in group]
        bits = tuple(int(labels[b] in adjacency[labels[a]])
                     for b in range(1, len(labels)) for a in range(b))
        minimum = bits if minimum is None else min(minimum, bits)
    return len(vertices), minimum


def connected(vertices, edges):
    adjacency = {v: set() for v in vertices}
    for a, b in edges:
        adjacency[a].add(b)
        adjacency[b].add(a)
    reached = {next(iter(vertices))}
    while True:
        expanded = reached | set().union(*(adjacency[v] for v in reached))
        if expanded == reached:
            return len(reached) == len(vertices)
        reached = expanded


def missing_key(edges):
    adjacency = [set() for _ in range(12)]
    for a, b in edges:
        adjacency[a].add(b)
        adjacency[b].add(a)
    unseen = {v for v in range(12) if adjacency[v]}
    components = []
    while unseen:
        todo = {min(unseen)}
        while True:
            larger = todo | set().union(*(adjacency[v] for v in todo))
            if larger == todo:
                break
            todo = larger
        unseen -= todo
        subedges = {e for e in edges if e[0] in todo}
        components.append(component_key(sorted(todo), subedges))
    return tuple(sorted(components))


def fresh_missing_classes():
    # A connected nontrivial component with <=5 edges has order2..6.
    types = {}
    for n in range(2, 7):
        all_edges = list(combinations(range(n), 2))
        for r in range(n - 1, min(5, len(all_edges)) + 1):
            for chosen in combinations(all_edges, r):
                if connected(set(range(n)), chosen):
                    types.setdefault(component_key(range(n), chosen), (n, r))
    entries = sorted(types.items())
    catalogue = {(): 0}

    def append(start, components, order, edges):
        for i in range(start, len(entries)):
            key, (n, r) = entries[i]
            if edges + r <= 5 and order + n <= 12:
                next_components = components + (key,)
                catalogue[next_components] = edges + r
                append(i, next_components, order + n, edges + r)
    append(0, (), 0, 0)
    assert Counter(catalogue.values()) == {0: 1, 1: 1, 2: 2, 3: 5, 4: 11, 5: 26}
    return catalogue


def audit(path):
    data = json.loads(path.read_text())
    base = [tuple(t) for t in data["base_packing"]]
    base_edges = [e for t in base for e in combinations(t, 2)]
    assert len(base) == 20 and len(base_edges) == len(set(base_edges)) == 60
    leave = COMPLETE - set(base_edges)
    assert len(leave) == 6 and all(sum(v in e for e in leave) == 1 for v in range(12))
    assert leave == {tuple(e) for e in data["base_leave_perfect_matching"]}

    expected = fresh_missing_classes()
    seen = set()
    sizes, slacks, branches = Counter(), Counter(), Counter()
    for record in data["certificates"]:
        missing = {tuple(e) for e in record["missing_edges"]}
        assert missing <= COMPLETE and len(missing) <= 5
        key = missing_key(missing)
        assert key in expected and key not in seen
        seen.add(key)
        edges = COMPLETE - missing
        packing = [tuple(t) for t in record["packing"]]
        spent = set()
        for t in packing:
            assert len(set(t)) == 3 and tuple(sorted(t)) == t
            boundary = set(combinations(t, 2))
            assert boundary <= edges and not spent & boundary
            spent |= boundary
        assert len(packing) >= 18
        left, right = map(set, record["partition"])
        assert not left & right and left | right == set(range(12))
        assert len(left) == len(right) == 6
        assert all((a in left) == (b in left) for a, b in missing)
        cover = {tuple(e) for e in record["internal_cover"]}
        assert cover == {e for e in edges if (e[0] in left) == (e[1] in left)}
        assert len(cover) == 30 - len(missing)
        for triangle in combinations(range(12), 3):
            boundary = set(combinations(triangle, 2))
            if boundary <= edges:
                assert boundary & cover
        # Degree-independent claimed boundary bound, then Δ<=11 corollary.
        assert len(cover) + len(missing) + 6 <= 2 * len(packing)
        slack = 2 * len(packing) - len(cover) - 2 * len(missing)
        assert slack == record["budget_slack"] and slack >= 1
        sizes[len(packing)] += 1
        slacks[slack] += 1
        branches[record["construction_case"]] += 1
    assert seen == set(expected)

    missing_path = {(a, a+1) for a in range(2, 8)}
    edges = COMPLETE - missing_path
    odd = {v for v in range(12) if sum(v in e for e in edges) % 2}
    assert len(edges) == 60 and len(odd) == 10
    packing_upper = (len(edges) - (len(odd) + 1)//2)//3
    assert packing_upper == 18
    # A separate explicit relabelling gives the matching lower bound as well.
    # Three missing path edges go into the leave; two more belong to the
    # prescribed triangle(3,4,5), and the final missing edge costs one block.
    relabel = {0: 3, 3: 2, 1: 4, 6: 0, 4: 5, 10: 6,
               2: 7, 11: 8, 5: 1, 7: 9, 8: 10, 9: 11}
    assert len(set(relabel.values())) == 12
    path_packing = [tuple(sorted(relabel[v] for v in t)) for t in base]
    path_packing = [t for t in path_packing if not set(combinations(t, 2)) & missing_path]
    path_spent = [e for t in path_packing for e in combinations(t, 2)]
    assert len(path_packing) == 18
    assert len(path_spent) == len(set(path_spent)) == 54
    assert set(path_spent) <= edges
    # Verify every bipartition, including unbalanced cuts.
    maximum_cut = 0
    balanced_maximum = 0
    for mask in range(1 << 12):
        cut = sum(((mask >> a) ^ (mask >> b)) & 1 for a, b in edges)
        maximum_cut = max(maximum_cut, cut)
        if mask.bit_count() == 6:
            balanced_maximum = max(balanced_maximum, cut)
    assert maximum_cut == 35 and balanced_maximum == 35
    # A direct 35-edge bipartite subgraph certifies the matching cover upper
    # bound. The lower bound for arbitrary covers follows separately from
    # Mantel's equality case, as discussed in the report.
    isolates = set(range(12)) - set(range(2, 9))
    assert len(isolates) == 5
    assert all(tuple(sorted((a, b))) in edges for a in isolates for b in range(2, 9))
    return dict(status="pass", independent_missing_graph_classes=len(expected),
                counts_by_missing_edges=dict(sorted(Counter(expected.values()).items())),
                checked_packing_sizes=dict(sorted(sizes.items())),
                degree_eleven_slack_distribution=dict(sorted(slacks.items())),
                producer_branch_counts=dict(sorted(branches.items())),
                six_edge_path=dict(block_edges=60, odd_vertices=len(odd),
                                   packing_upper_bound=packing_upper,
                                   exact_packing_number=18,
                                   checked_packing=path_packing,
                                   maximum_cut=maximum_cut,
                                   balanced_maximum_cut=balanced_maximum,
                                   exact_triangle_cover_by_Mantel_argument=25,
                                   full_boundary_charge=12,
                                   charged_budget=37, packing_credit_upper=36),
                input_sha256=sha256(path.read_bytes()).hexdigest(),
                checker_sha256=sha256(Path(__file__).read_bytes()).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificates", type=Path,
                        default=HERE.parent / "certificates.json")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = audit(args.certificates)
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
