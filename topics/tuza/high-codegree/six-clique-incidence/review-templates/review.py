"""Fresh structural joins and Q-first local upper bounds for fixed templates."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
import shlex
import tempfile

sys.dont_write_bytecode = True
import check_singletons

HERE = Path(__file__).resolve().parent


def geometry(template):
    blocks = template["blocks"]
    assert len(blocks) == len(set(blocks))
    pairs = set()
    for block in blocks:
        assert 0 <= block < 64
        vertices = [v for v in range(6) if block >> v & 1]
        assert len(vertices) >= 2
        inside = set(combinations(vertices, 2))
        assert not pairs & inside
        pairs |= inside
    part = set(template["part"])
    assert len(part) == 3 and part <= set(range(6))
    required = {b: selected for b, selected in template["requirements"]}
    assert len(required) == len(template["requirements"])
    assert set(required) <= set(blocks)
    for b in blocks:
        selected = required.get(b, 0)
        assert selected & ~b == 0
        vertices = [v for v in range(6) if b >> v & 1]
        for a, c in combinations(vertices, 2):
            if (a in part) != (c in part):
                assert selected >> a & 1 or selected >> c & 1
    block_id = {b: 6+i for i, b in enumerate(blocks)}
    core_edges = set(combinations(range(6), 2))
    for b, page in block_id.items():
        core_edges |= {(v, page) for v in range(6) if b >> v & 1}
    packing = [tuple(t) for t in template["clique_packing"]]
    assert all(set(t) <= set(range(6)) for t in packing)
    for a, b in template["kept_pages"]:
        matches = [block for block in blocks if block >> a & 1 and block >> b & 1]
        assert len(matches) == 1
        packing.append(tuple(sorted((a, b, block_id[matches[0]]))))
    spent = set()
    for triangle in packing:
        assert len(set(triangle)) == 3
        boundary = set(combinations(sorted(triangle), 2))
        assert boundary <= core_edges and not boundary & spent
        spent |= boundary
    selected_core = {e for e in combinations(range(6), 2)
                     if (e[0] in part) == (e[1] in part)}
    assert len(selected_core) == 6
    # Every triangle using a clique edge must already meet the selected core
    # edges or a required exterior spoke.
    selected_required = {(v, block_id[b]) for b, bits in required.items()
                         for v in range(6) if bits >> v & 1}
    for triangle in combinations(range(6+len(blocks)), 3):
        boundary = set(combinations(triangle, 2))
        if boundary <= core_edges and any(max(e) < 6 for e in boundary):
            assert boundary & (selected_core | selected_required)
    states = []
    for center in range(6):
        ordered = sorted((b for b in blocks if b >> center & 1),
                         key=lambda b: (b.bit_count(), b))
        weights = tuple(b.bit_count()-1 for b in ordered)
        assert sum(weights) <= 5
        page_spent = sum(1 << i for i, b in enumerate(ordered)
                         if (center, block_id[b]) in spent)
        requirements = sum(1 << i for i, b in enumerate(ordered)
                           if required.get(b, 0) >> center & 1)
        free = ((1 << len(ordered))-1) ^ page_spent
        states.append((weights, free, requirements))
    return states, 6 - 2 * len(packing)


def replay(templates_path, hints_path, oracle_path, singletons_path):
    templates = json.loads(templates_path.read_text())
    assert len(templates) == len({t["orbit"] for t in templates}) == 41
    needs = defaultdict(set)
    joined = []
    for template in templates:
        states, base = geometry(template)
        joined.append((states, base))
        for signature, free, required in states:
            needs[signature].add((free, required))
    signatures = sorted(needs)
    hints = json.loads(hints_path.read_text())
    assert signatures == [tuple(w) for w in hints["signatures"]]
    hint_input = "".join(" ".join(map(str, (i, sig, graph, len(signatures[sig]), *signatures[sig])))+"\n"
                         for i, (sig, graph) in enumerate(hints["hints"]))
    singleton_run = subprocess.run([str(singletons_path.resolve())], input=hint_input,
                                   capture_output=True, text=True, check=True)
    singleton_record = check_singletons.verify(hints, singleton_run.stdout)
    singleton_record["certificates_sha256"] = sha256(singleton_run.stdout.encode()).hexdigest()
    lines = [str(len(signatures))]
    for signature in signatures:
        states = sorted(needs[signature])
        lines.append(" ".join(map(str, (len(signature), *signature, len(states)))))
        lines += [f"{free} {required}" for free, required in states]
    lines.append(str(len(hints["hints"])))
    lines += [f"{sig} {graph}" for sig, graph in hints["hints"]]
    completed = subprocess.run([str(oracle_path.resolve())], input="\n".join(lines)+"\n",
                               capture_output=True, text=True, check=True)
    fields = iter(map(int, completed.stdout.split()))
    assert next(fields) == len(signatures)
    local_certificates = dict(full=next(fields), partial=next(fields))
    bounds = {}
    domain = []
    for index, signature in enumerate(signatures):
        assert next(fields) == index
        labelled, removed, states = next(fields), next(fields), next(fields)
        domain.append(dict(signature=signature, labelled_graphs=labelled,
                           positively_removed=removed, live=labelled-removed, states=states))
        for _ in range(states):
            free, required, bound, graph = (next(fields) for _ in range(4))
            bounds[signature, free, required] = bound, graph
    assert next(fields, None) is None
    checked = []
    for template, (states, base) in zip(templates, joined):
        local = [bounds[state][0] for state in states]
        assert base+sum(local) == template["upper_deficit"] <= 0
        checked.append(dict(orbit=template["orbit"], upper_deficit=base+sum(local),
                            producer_deficit=template["upper_deficit"], base=base,
                            site_costs=local, adversarial_sites=[bounds[state][1] for state in states]))
    result = dict(structural_templates=len(templates), signatures=domain,
                  cost_histogram=dict(Counter(row["upper_deficit"] for row in checked)),
                  positive_deficit_orbits=[row["orbit"] for row in checked if row["upper_deficit"] > 0],
                  singleton_removals=singleton_record, local_certificates=local_certificates,
                  templates=checked,
                  input_sha256=sha256(templates_path.read_bytes()).hexdigest(),
                  source_sha256={p.name: sha256(p.read_bytes()).hexdigest()
                                 for p in (Path(__file__), HERE/"local.cpp", HERE/"singletons.cpp",
                                           HERE/"check_singletons.py", hints_path)})
    assert not result["positive_deficit_orbits"]
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--templates", type=Path, default=HERE/"templates.json")
    parser.add_argument("--hints", type=Path, default=HERE/"positive-hints.json")
    parser.add_argument("--cxx", default="c++")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="six-clique-review-") as temporary:
        binaries = {}
        for name in ("local", "singletons"):
            binary = Path(temporary)/name
            subprocess.run([*shlex.split(args.cxx), "-std=c++20", "-O3", "-Wall", "-Wextra",
                            "-pedantic", str(HERE/f"{name}.cpp"), "-o", str(binary)], check=True)
            binaries[name] = binary
        result = replay(args.templates, args.hints, binaries["local"], binaries["singletons"])
    if args.output:
        args.output.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({k:v for k,v in result.items() if k!="templates"}, indent=2))


if __name__ == "__main__":
    main()
