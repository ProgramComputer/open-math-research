"""Replay the endpoint compatibility and three-center reduction for P3 + K1."""
import argparse
from collections import defaultdict
from itertools import combinations, permutations, product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "code"))
from link_census import decode_graph6


def run(exe, rows):
    data = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    return subprocess.check_output([str(exe)], input=data, text=True).splitlines()


def neighbors(adj, v):
    return {i for i in range(len(adj)) if adj[v] >> i & 1}


def vertex_pairs(vertices):
    return set(combinations(sorted(vertices), 2))


def induced(adj, vertices):
    return {(i, j) for i, j in combinations(range(len(vertices)), 2)
            if adj[vertices[i]] >> vertices[j] & 1}


def encode(adj, tips, private):
    def private_mask(v):
        return sum(1 << i for i, w in enumerate(private) if adj[v] >> w & 1)
    return (len(private), *map(private_mask, private), *map(private_mask, tips))


def rooted_sides(links):
    labels = defaultdict(list)
    roots = defaultdict(set)
    for name in links:
        adj = decode_graph6(name)
        for r in range(len(adj)):
            common = neighbors(adj, r)
            if len(common) != 4:
                continue
            private = sorted(set(range(len(adj))) - common - {r})
            for tips in permutations(sorted(common)):
                if induced(adj, tips) == {(0, 1), (1, 2)}:
                    roots[name].add(r)
                    labels[encode(adj, tips, private)].append((name, r))
        if not roots[name]:
            raise ValueError("catalogue returned a graph without the required root")
    return labels, roots


def profile_rows(exe, sides):
    rows = [tuple(map(int, row.split())) for row in run(exe, [(len(sides),), *sides])]
    if len(rows) != len(sides) or any(len(r) != 256 for r in rows):
        raise ValueError("incomplete profile table")
    return rows


def triangles(edges):
    edges = set(edges)
    vertices = sorted({v for e in edges for v in e})
    return {t: vertex_pairs(t) for t in combinations(vertices, 3) if vertex_pairs(t) <= edges}


def pair_templates():
    tips = range(2, 6)
    edges = sorted({(0, 1), (2, 3), (3, 4)} | set(product((0, 1), tips)))
    def bits(es):
        return sum(1 << edges.index(e) for e in es)
    def state(mask, v):
        return sum(1 << i for i, t in enumerate(tips) if mask >> edges.index((v,t)) & 1)
    masks = [bits(es) for es in triangles(edges).values()]
    packs = {0}
    for tri in masks:
        packs.update([p | tri for p in packs if not p & tri])
    rim = bits([(2, 3), (3, 4)])
    costs = {}
    for cover in range(1 << len(edges)):
        if any(not cover & tri for tri in masks):
            continue
        for packed in packs:
            if packed & rim & ~cover:
                continue
            states = tuple(16 * state(packed,v) + state(cover,v) for v in (0,1))
            cost = cover.bit_count() - 2 * (packed.bit_count() // 3)
            costs[states] = min(costs.get(states, 100), cost)
    # Cheap core choices first speeds up positive pair searches.
    return sorted(((*states, cost) for states, cost in costs.items()), key=lambda r: r[2])


def prune(roots, labels, failures):
    support = defaultdict(set)
    for i, j in failures:
        for a, r in labels[i]:
            for b, s in labels[j]:
                support[a,r].add(b)
                support[b,s].add(a)
    live = set(roots)
    rounds = [len(live)]
    while True:
        kept = {a for a in live if all(support[a,r] & live for r in roots[a])}
        if live == kept:
            return live, support, rounds
        live = kept
        rounds.append(len(live))


def triple_options(live, roots):
    options = []
    for name in sorted(live):
        g = decode_graph6(name)
        if len(g) != 11 or len(roots[name]) != 2:
            raise ValueError("different surviving root structure")
        for r, q in permutations(sorted(roots[name])):
            nr, nq = neighbors(g,r), neighbors(g,q)
            leaves = nr & nq
            if q not in nr or len(leaves) != 2:
                raise ValueError("centers and universal leaves do not agree")
            z, = nr - leaves - {q}
            y, = nq - leaves - {r}
            for pair in permutations(sorted(leaves)):
                tips = [*pair,z,y]
                core = [r,q,*tips]
                base = {(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5)}
                seen = induced(g,core)
                flag = (4,5) in seen
                if seen != (base | ({(4,5)} if flag else set())):
                    raise ValueError("induced endpoint core differs")
                private = sorted(set(range(len(g))) - set(core))
                options.append((name, flag, encode(g,tips,private)))
    return options


def triple_rows(flag, templates):
    pairs = list(combinations(range(3), 2))
    spikes = {pair: 5 + i for i, pair in enumerate(pairs)}
    edges = set(pairs) | set(product(range(3), (3,4)))
    tips = []
    for v in range(3):
        incident = [s for pair, s in spikes.items() if v in pair]
        edges.update((v,s) for s in incident)
        tips.append([3,4,*incident])
        if flag:
            edges.add(tuple(incident))
    ts = triangles(edges)
    marked = {e for e in edges if e[0] < 3}
    checked = []
    for row in templates:
        packing = [tuple(t) for t in row["packing"]]
        cover = set(map(tuple,row["cover"]))
        used = set().union(*(ts[t] for t in packing))
        if (len(used) != 3 * len(packing) or not cover <= edges
                or not used - marked <= cover
                or any(es & marked and not es & cover for es in ts.values())):
            raise ValueError("invalid three-center certificate")
        def boundary(es, v):
            return sum(1 << i for i,c in enumerate(tips[v]) if (v,c) in es)
        coords = [16 * boundary(used,v) + boundary(cover,v) for v in range(3)]
        checked.append((coords,len(cover) - 2*len(packing)))
    return checked


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--geng", type=Path, required=True)
    ap.add_argument("--cxx", default="c++")
    ap.add_argument("--record", type=Path, help="write a separate verification record")
    args = ap.parse_args()
    with tempfile.TemporaryDirectory() as build:
        def compile_stage(name):
            dest = Path(build) / name
            subprocess.run([args.cxx, "-std=c++20", "-O3", str(HERE / (name+".cpp")),
                            "-o", str(dest)], check=True)
            return dest
        catalogue = compile_stage("link-catalogue")
        profiles = compile_stage("profiles")
        support_exe = compile_stage("pair-support")
        links = []
        enumerated = []
        for n in range(5,12):
            g6 = subprocess.check_output([str(args.geng.resolve()), "-cq", "-d2", "-D4", str(n)])
            enumerated.append(len(g6.splitlines()))
            links.extend(subprocess.check_output([str(catalogue)], input=g6).decode().splitlines())
        labels, roots = rooted_sides(links)
        sides = list(labels)
        rows = profile_rows(profiles,sides)
        core = pair_templates()
        failures = [tuple(map(int,s.split())) for s in
                    run(support_exe, [(len(rows),len(core)), *core, *rows])]
        live, support, rounds = prune(roots, list(labels.values()), failures)
        options = triple_options(live,roots)
        flag_of = {name: flag for name,flag,side in options}
        if any(flag_of[a] != flag_of[b] for a in live for r in roots[a]
               for b in support[a,r] & live):
            raise ValueError("a mixed spike triangle needs checking")
        triple_profiles = profile_rows(profiles,[row[2] for row in options])
        results = []
        libraries = json.loads((HERE / "triple-templates.json").read_text())
        for flag in (False, True):
            templates, = [r["templates"] for r in libraries if r["spike_edges"] == flag]
            choices = triple_rows(flag,templates)
            candidates = sorted({p for p, opt in zip(triple_profiles, options) if opt[1] == flag})
            tested = 0
            for triple in product(candidates,repeat=3):
                if not any(cost + sum(p[i] for p,i in zip(triple,coords)) <= 0
                           for coords,cost in choices):
                    raise ValueError("uncovered three-center configuration")
                tested += 1
            results.append({"spike_edges":flag,"templates":len(choices),"profiles":len(candidates),
                            "ordered_triples_checked":tested})
    report = {"connected_graphs_by_order_5_to_11":enumerated,"link_types":len(links),
              "root_labellings":sum(map(len,labels.values())),"encoded_sides":len(rows),
              "core_pair_states":len(core),"failed_unordered_side_pairs":len(failures),
              "type_counts_after_pruning":rounds,"surviving_graph6":sorted(live),
              "labelled_triple_side_options":len(options),"three_center_tests":results}
    out = json.dumps(report,indent=2) + "\n"
    if args.record:
        args.record.write_text(out)
    elif report != json.loads((HERE / "results.json").read_text()):
        raise ValueError("changed finite classification")
    print(out,end="")


if __name__ == "__main__":
    main()
