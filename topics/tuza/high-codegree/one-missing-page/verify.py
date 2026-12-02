"""Positive replay for a six-clique with exactly one missing, separated page."""
import argparse
from collections import Counter
from itertools import combinations, permutations
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CENTERS = tuple(range(6))
EDGES = list(combinations(CENTERS, 2))
PAGES = set(EDGES) - {(0, 1)}


def require(test, message):
    if not test:
        raise ValueError(message)


def index_pair(a, b):
    return (a, b) if a < b else (b, a)


def domain(k):
    """Enumerate all exterior graphs on six positions, up to allowed relabellings."""
    permutations_of_edges = []
    for pages in permutations(range(k)):
        for private in permutations(range(k, 6)):
            order = pages + private
            permutations_of_edges.append([
                1 << EDGES.index(index_pair(order[a], order[b])) for a, b in EDGES])
    seen = set()
    representatives = []
    labelled = 0
    for mask in range(1 << len(EDGES)):
        if mask in seen:
            continue
        edges = [i for i in range(15) if mask >> i & 1]
        orbit = {sum(mapping[i] for i in edges) for mapping in permutations_of_edges}
        seen.update(orbit)
        degrees = [sum(v in EDGES[i] for i in edges) for v in CENTERS]
        if max(degrees[:k]) > 4:
            continue
        if k == 5 and (min(degrees[:k]) < 1 or degrees[5] == 1):
            continue
        labelled += len(orbit)
        representatives.append(mask)
    require(len(seen) == 32768, "incomplete site enumeration")
    return representatives, labelled


def local_tables(compiler):
    domains = {k: domain(k) for k in (4, 5)}
    sites = [(m, k) for k, (representatives, _) in domains.items() for m in representatives]
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "profiles"
        subprocess.run([compiler, "-std=c++20", "-O3", HERE / "site-profiles.cpp", "-o", binary],
                       check=True)
        data = subprocess.check_output([binary], text=True,
                                      input="".join(f"{m} {k}\n" for m, k in sites))
    affected = []
    envelope = {}
    counts = Counter()
    lines = data.splitlines()
    require(len(lines) == len(sites), "missing profile")
    for (site, k), line in zip(sites, lines):
        reported, size, removal, *cost = map(int, line.split())
        require((reported, size) == (site, k), "wrong site identity")
        if removal:
            require(k == 5 and removal in (1, 2) and not cost, "invalid singleton outcome")
            counts[removal] += 1
            continue
        n = 1 << k
        require(len(cost) == n*n and max(cost) < 99, "incomplete site prices")
        if k == 4:
            affected.append(cost)
        else:
            for f in range(n):
                for q in range(n):
                    key = (f.bit_count(), q.bit_count(), (f & q).bit_count())
                    envelope[key] = max(envelope.get(key, -99), cost[n*f+q])
    return affected, envelope, {
        "labelled_sites": {str(k): total for k, (_, total) in domains.items()},
        "affected_types": len(affected), "ordinary_types": len(domains[5][0]),
        "ordinary_matching_removals": counts[1], "ordinary_augmented_removals": counts[2],
        "ordinary_remaining": len(domains[5][0])-sum(counts.values())}


def templates(envelope):
    states = {}
    records = json.loads((HERE / "templates.json").read_text())
    for record in records:
        core = [tuple(t) for t in record["packed_clique_triangles"]]
        kept = {tuple(e) for e in record["kept_pages"]}
        require(len(kept) == len(record["kept_pages"]) and kept <= PAGES,
                "nonexistent or repeated page")
        used = set(kept)
        for t in core:
            boundary = set(combinations(t, 2))
            require(len(t) == 3 and len(set(t)) == 3 and len(boundary) == 3
                    and boundary <= set(EDGES) and not boundary & used, "invalid core packing")
            used.update(boundary)
        part = set(record["first_triple"])
        require(len(part) == 3 and part <= set(CENTERS), "invalid clique partition")
        requested = [set(row) for row in record["required_page_spokes"]]
        require(len(requested) == 6, "bad spoke assignment")
        for a, b in PAGES:
            require((a in part) == (b in part) or b in requested[a] or a in requested[b],
                    "uncovered crossing page")
        constant = 6 - 2*(len(kept)+len(core))
        ends = []
        for a in CENTERS:
            neighbours = [v for v in CENTERS if index_pair(a,v) in PAGES]
            require(requested[a] <= set(neighbours), "invalid prescribed spoke")
            free = sum(1 << j for j, v in enumerate(neighbours) if index_pair(a,v) not in kept)
            chosen = sum(1 << j for j, v in enumerate(neighbours) if v in requested[a])
            if a < 2:
                ends.append(16*free+chosen)
            else:
                key = (free.bit_count(), chosen.bit_count(), (free & chosen).bit_count())
                constant += envelope[key]
        require(ends == record["endpoint_states"] and constant == record["upper_constant"],
                "stored boundary cost disagrees")
        for permutation in permutations(range(4)):
            translate = mask_map(permutation)
            a,b = (translate[v] for v in ends)
            for pair in [(a,b), (b,a)]:
                states[pair] = min(states.get(pair, 99), constant)
    return sorted((i,j,c) for (i,j),c in states.items()),len(records)


def mask_map(perm):
    remap = [sum(1 << perm[i] for i in range(4) if m >> i & 1) for m in range(16)]
    return [16*remap[s//16]+remap[s%16] for s in range(256)]


def check_all_pairs(tables, states):
    """Bit b is set exactly when the endpoint class b meets the given budget."""
    n = len(tables)
    all_bits = (1 << n)-1
    needed = {(j, -c-a[i]) for a in tables for i,j,c in states}
    for perm in permutations(range(4)):
        remap = mask_map(perm)
        permitted = {}
        for j, budget in needed:
            v = remap[j]
            permitted[j,budget] = sum(1 << b for b,t in enumerate(tables) if t[v] <= budget)
        for a in tables:
            covered = 0
            for i,j,c in states:
                covered |= permitted[j,-c-a[i]]
                if covered == all_bits:
                    break
            require(covered == all_bits, "uncovered endpoint identification")
    return 24*n*n


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cxx", default="c++")
    parser.add_argument("--record", type=Path, help="optional output path")
    args = parser.parse_args()
    affected, envelope, report = local_tables(args.cxx)
    states,count = templates(envelope)
    report.update(core_templates=count, endpoint_state_pairs=len(states),
                  checked_ordered_endpoint_identifications=check_all_pairs(affected,states))
    data = json.dumps(report,indent=2)+"\n"
    if args.record:
        args.record.write_text(data)
    else:
        require(report == json.loads((HERE/"results.json").read_text()), "stored counts disagree")
    print(data,end="")


if __name__ == "__main__":
    main()
