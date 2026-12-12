"""Independent check from the labeled neighborhoods; uses only the standard library."""

import gzip
import json
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def edge(a, b):
    return (a, b) if a < b else (b, a)


slots = tuple(combinations(range(5), 2))
tip_permutations = tuple(permutations(range(4)))
external = 22
topic = Path(__file__).resolve().parents[1]


def unpack(code):
    require(type(code) is int and 0 <= code < 1 << 30, ("invalid site code", code))
    masks = [(code >> (4 * i)) & 15 for i in range(5)]
    internal = {p for i, p in enumerate(slots) if code & (1 << (20 + i))}
    return masks, internal


@cache
def canonical_renamings(code):
    """One canonical slot labeling for each single global permutation of tip names."""
    contacts, inside = unpack(code)
    images = []
    for perm in tip_permutations:
        masks = [
            sum((int(mask & (1 << old) != 0) << new) for new, old in enumerate(perm))
            for mask in contacts
        ]
        groups = [
            [i for i, n in enumerate(masks) if n == m] for m in sorted(set(masks))
        ]
        lo = sum(val << (4 * i) for i, val in enumerate(sorted(masks)))
        hi = min(
            sum(1 << k for k, (i, j) in enumerate(slots) if edge(p[i], p[j]) in inside)
            for ps in product(*(permutations(group) for group in groups))
            for p in [sum(ps, ())]
        )
        images.append(lo | hi << 20)
    return images


@cache
def canon(t):
    return min(
        tuple(sorted(images)) for images in zip(*(canonical_renamings(c) for c in t))
    )


def table_lines(directory, name):
    """Read the packaged table in either uncompressed or gzip form."""
    plain = directory / name
    compressed = directory / (name + ".gz")
    require(
        plain.is_file() != compressed.is_file(),
        ("missing or duplicated table", directory, name),
    )
    if plain.is_file():
        return plain.read_text(encoding="ascii").splitlines()
    with gzip.open(compressed, "rt", encoding="ascii") as stream:
        return stream.read().splitlines()


def residuals(directory):
    computed = Counter()
    domains = []
    for line in table_lines(directory, "gap-domains.tsv"):
        n, *items = map(int, line.split())
        require(n > 0 and len(set(items)) == len(items) == n, "bad residual domain")
        domains.append(items)
    require(len(domains) % 3 == 0, "incomplete residual box")
    for i in range(0, len(domains), 3):
        for t in product(*domains[i : i + 3]):
            computed[canon(tuple(sorted(t)))] += 1
    ref = {}
    for line in table_lines(directory, "canonical.tsv"):
        a, b, c, count = map(int, line.split())
        require((a, b, c) not in ref, "duplicated canonical table entry")
        ref[a, b, c] = count
    require(ref == computed, "canonical.tsv disagrees")
    return computed, len(domains) // 3


def neighborhood(t):
    known = set(combinations(range(3), 2)) | set(product(range(3), range(3, 7)))
    groups = []
    for center, code in enumerate(t):
        masks, inside = unpack(code)
        start = 7 + 5 * center
        live = [
            i for i, mask in enumerate(masks) if mask or any(i in p for p in inside)
        ]
        groups.append(tuple(start + i for i in live))
        known.update((center, start + i) for i in live)
        known.update((start + i, start + j) for i, j in inside)
        for i in live:
            known.update((3 + j, start + i) for j in range(4) if masks[i] & (1 << j))
    # The exact links close every named pair except cross-wing private pairs.
    cross = {edge(u, v) for s, t in combinations(groups, 2) for u, v in product(s, t)}
    named = tuple(range(7)) + sum(groups, ())
    # An unseen vertex lies outside all three center stars.
    unseen = {edge(u, external) for u in named if u >= 3}
    return known, cross, named, unseen


def rows_of(pairs):
    rows = [0] * 23
    for u, v in pairs:
        rows[u] |= 1 << v
        rows[v] |= 1 << u
    return rows


def infeasible(rows, pairs):
    if any(row.bit_count() > 11 for row in rows):
        return "degree"
    if any((rows[i] & rows[j]).bit_count() > 5 for i, j in pairs):
        return "book"
    return None


def read_graph_items(items, count, named, reason):
    parsed = []
    for item in items:
        require(
            isinstance(item, list)
            and len(item) == count
            and all(type(x) is int and x in named for x in item)
            and len(set(item)) == count,
            (reason, "bad vertices", item),
        )
        parsed.append(tuple(sorted(item)))
    require(len(set(parsed)) == len(parsed), (reason, "duplicated items"))
    return parsed


def check_leaf(node, named, can_add, fixed, rows, counts):
    require(
        set(node) == {"P", "X", "optional", "insurance"},
        ("unexpected literal keys", node.keys()),
    )
    pt = read_graph_items(node["P"], 3, named, "packing")
    x = set(read_graph_items(node["X"], 2, named, "purchased"))
    opt = set(read_graph_items(node["optional"], 2, named, "conditional purchase"))
    ins = node["insurance"]
    require(
        len(set(ins)) == len(ins) and all(type(i) is int and 3 <= i < 7 for i in ins),
        "insurance",
    )
    require(
        x <= fixed and all(e in can_add and external not in e for e in opt),
        "nonexistent fixed purchase or impossible conditional purchase",
    )
    side_seq = [e for t in pt for e in combinations(t, 2)]
    packed = set(side_seq)
    require(pt and packed <= fixed and len(side_seq) == len(packed), "invalid packing")
    slack = sum(11 - rows[i].bit_count() for i in ins)
    budget = len(x) + len(opt) + slack
    require(budget <= 2 * len(pt), ("over budget", budget, len(pt)))
    purchase = x | opt | {(v, external) for v in ins}

    # For each possible uncovered triangle, add exactly its missing sides to
    # the forced graph. Any actual completion containing it contains this test
    # graph, so an exceeded degree or book proves its impossibility.
    best = {}

    def obstruction(add):
        if add not in best:
            trial = rows.copy()
            for u, v in add:
                trial[u] |= 1 << v
                trial[v] |= 1 << u
            best[add] = infeasible(trial, fixed | set(add))
        return best[add]

    for u, v in packed - x:
        for w in (*named, external):
            if w in (u, v):
                continue
            sides = {edge(u, w), edge(v, w)}
            if sides & purchase:
                continue
            missing = sides - fixed
            if not missing <= can_add:
                continue
            cause = obstruction(tuple(sorted(missing)))
            require(cause, ("uncovered possible triangle", (u, v, w), missing))
            counts["candidate_exclusions_" + cause] += 1
            if w == external:
                counts["unseen_candidate_exclusions"] += 1
    counts["literals"] += 1
    counts["packed_triangles"] += len(pt)
    counts["insured_leaves"] += int(bool(ins))
    counts["positive_insurance_cost_leaves"] += int(slack > 0)
    counts["conditionally_purchased_leaves"] += int(bool(opt))
    counts["equality_budgets"] += int(budget == 2 * len(pt))
    counts["maximum_insurance_cost"] = max(counts["maximum_insurance_cost"], slack)


def check_tree(t, tree, counts):
    original, cross, named, unseen = neighborhood(t)
    require(len(named) == 22, ("unexpected padding in residual certificate", t))
    base_rows = rows_of(original)
    require(
        all(base_rows[c].bit_count() == 11 for c in range(3)), "nonsaturated center"
    )
    require(
        all(
            (base_rows[c] & base_rows[d]).bit_count() == 5
            for c, d in combinations(range(3), 2)
        ),
        "center-pair common neighborhood",
    )

    def visit(node, present, absent, depth):
        fixed = original | present
        rows = rows_of(fixed)
        obstruction = infeasible(rows, fixed)
        if set(node) == {"impossible"}:
            require(
                node["impossible"] is True and obstruction,
                ("unjustified infeasibility", t, present),
            )
            counts["pruned_" + obstruction] += 1
            return
        require(
            not obstruction,
            ("inconsistent premises outside prune", t, present, obstruction),
        )
        unknown = cross - present - absent
        counts["maximum_depth"] = max(counts["maximum_depth"], depth)
        if "edges" in node:
            require(
                set(node) == {"edges", "none", "branches"}, "unexpected decision keys"
            )
            seq = read_graph_items(node["edges"], 2, named, "decision")
            require(
                seq and set(seq) <= unknown and len(node["branches"]) == len(seq),
                "split misses possibilities or uses fixed edge",
            )
            counts["decisions"] += 1
            visit(node["none"], present, absent | set(seq), depth + 1)
            failed = set(absent)
            for e, child in zip(seq, node["branches"]):
                visit(child, present | {e}, failed, depth + 1)
                failed = failed | {e}
        else:
            check_leaf(node, named, unknown | unseen, fixed, rows, counts)

    visit(tree, set(), set(), 0)


def unique_keys(items):
    result = dict(items)
    require(len(result) == len(items), "duplicate JSON key")
    return result


def main():
    data = json.loads(
        (topic / "literals" / "certificates.json").read_text(),
        object_pairs_hook=unique_keys,
    )
    seen = set()
    for folder in ("sparse", "saturated"):
        records, boxes = residuals(topic / folder)
        counts = Counter(
            boxes=boxes,
            representatives=len(records),
            raw_occurrences=sum(records.values()),
        )
        for triple in sorted(records):
            key = " ".join(map(str, triple))
            require(key in data, ("missing certificate", folder, key))
            try:
                check_tree(triple, data[key], counts)
            except (ValueError, KeyError) as err:
                raise ValueError(("rejected certificate", folder, key)) from err
            seen.add(key)
        print(folder, dict(sorted(counts.items())), flush=True)
    require(seen == set(data), "unused certificate in bundle")


if __name__ == "__main__":
    main()
