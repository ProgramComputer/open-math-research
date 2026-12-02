"""Regenerate the matching-link incidence reductions and export the 93/636 boundary.

Only Python's standard library, a C++20 compiler and geng are required. Generated
profile tables are temporary. The output directory preserves the component
catalogue, final types, labelled one-edge maps and a compact verification record.
"""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
import json
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def decode(record):
    n = ord(record[0]) - 63
    adjacency = [0] * n
    bit = 0
    for b in range(1, n):
        for a in range(b):
            if (ord(record[1 + bit // 6]) - 63) >> (5 - bit % 6) & 1:
                adjacency[a] |= 1 << b
                adjacency[b] |= 1 << a
            bit += 1
    return adjacency


def common_order(adjacency, root):
    common = [v for v in range(len(adjacency)) if adjacency[root] >> v & 1]
    rim = [(a, b) for a, b in combinations(common, 2) if adjacency[a] >> b & 1]
    ordered = [v for edge in rim for v in edge]
    if len(ordered) != len(set(ordered)):
        raise ValueError("common neighborhood is not a matching")
    return ordered + [v for v in common if v not in ordered], rim


def rooted_input(types, shape):
    rows = []
    rooted_types = set()
    for record in types:
        adjacency = decode(record)
        for root, neighbors in enumerate(adjacency):
            if neighbors.bit_count() != 4:
                continue
            common, rim = common_order(adjacency, root)
            if len(rim) != shape:
                continue
            private = set(range(len(adjacency))) - set(common) - {root}
            if any(adjacency[a] >> v & 1 and adjacency[b] >> v & 1
                   for a, b in rim for v in private):
                raise ValueError("retained root has a shared-rim contact")
            rows.append((record, root))
            rooted_types.add(record)
    return rows, rooted_types


def core_costs(shape):
    rim = {(2, 3)} | ({(4, 5)} if shape == 2 else set())
    edges = sorted({(0, 1)} | rim | {(v, c) for v in (0, 1) for c in range(2, 6)})
    index = {edge: i for i, edge in enumerate(edges)}
    triangles = [sum(1 << index[e] for e in combinations(t, 2))
                 for t in combinations(range(6), 3)
                 if all(e in index for e in combinations(t, 2))]
    packings = {0}
    for triangle in triangles:
        packings |= {used | triangle for used in tuple(packings) if not used & triangle}
    costs = {}
    for cover in range(1 << len(edges)):
        if any(not cover & triangle for triangle in triangles):
            continue
        for used in packings:
            if any(a >= 2 and used >> i & 1 and not cover >> i & 1
                   for i, (a, b) in enumerate(edges)):
                continue
            states = []
            for v in (0, 1):
                spent = sum(1 << (c - 2) for c in range(2, 6) if used >> index[v, c] & 1)
                selected = sum(1 << (c - 2) for c in range(2, 6)
                               if cover >> index[v, c] & 1)
                states.append(16 * spent + selected)
            key = tuple(states)
            costs[key] = min(costs.get(key, 99), cover.bit_count() - 2 * (used.bit_count() // 3))
    return sorted((a, b, cost) for (a, b), cost in costs.items())


def write_rows(path, rows):
    path.write_text("".join(" ".join(map(str, row)) + "\n" for row in rows))


def parse_report(text):
    result = {"rounds": []}
    for line in text.splitlines():
        fields = line.split()
        if fields[0] == "round":
            result["rounds"].append(dict(number=int(fields[1]), removed=int(fields[2]),
                                         remaining=int(fields[3])))
        else:
            result[fields[0]] = int(fields[1])
    return result


def extra_constraints(maps_path, retained):
    support = defaultdict(set)
    for line in maps_path.read_text().splitlines():
        a, r, b, s, _ = line.split()
        if a not in retained or b not in retained:
            continue
        support[a, int(r)].add(b)
        support[b, int(s)].add(a)
    return [(record, root, len(targets), *sorted(targets))
            for (record, root), targets in sorted(support.items())]


def labelled_maps(maps_path, retained):
    """Convert rim-first coordinates to ascending actual neighbor-label order."""
    result = []
    cache = {}

    def coordinates(record, root):
        key = record, root
        if key not in cache:
            adjacency = decode(record)
            normalized, _ = common_order(adjacency, root)
            cache[key] = normalized, sorted(normalized)
        return cache[key]

    for line in maps_path.read_text().splitlines():
        a, r, b, s, permutation = line.split()
        if a not in retained or b not in retained:
            continue
        r, s = int(r), int(s)
        left, left_sorted = coordinates(a, r)
        right, right_sorted = coordinates(b, s)
        p = tuple(map(int, permutation))
        ordered = tuple(right_sorted.index(right[p[left.index(v)]]) for v in left_sorted)
        result.append((a, r, b, s, "".join(map(str, ordered))))
    return result


def run(geng, output_dir, cxx="c++", catalogue=None):
    output_dir = Path(output_dir).resolve()
    output_dir.mkdir(parents=True, exist_ok=True)
    compiler = shlex.split(cxx)
    with tempfile.TemporaryDirectory(prefix="book-four-incidence-") as directory:
        temporary = Path(directory)
        binaries = {}
        for name in ("component-catalogue", "full-side-profiles", "pair-supports"):
            binary = temporary / name
            subprocess.run([*compiler, "-std=c++20", "-O3", "-Wall", "-Wextra", "-pedantic",
                            str(HERE / f"{name}.cpp"), "-o", str(binary)], check=True)
            binaries[name] = binary

        catalogue_path = output_dir / "component-catalogue.g6"
        if catalogue is None:
            generator = Path(geng).resolve()
            input_path = temporary / "all-links.g6"
            with input_path.open("wb") as destination:
                for order in range(3, 12):
                    subprocess.run([str(generator), "-q", "-c", "-d2", "-D4", str(order)],
                                   stdout=destination, check=True)
            with input_path.open("rb") as source:
                completed = subprocess.run([str(binaries["component-catalogue"])], stdin=source,
                                           capture_output=True, check=True)
            catalogue_path.write_bytes(completed.stdout)
            generation = dict(mode="fresh", command="geng -q -c -d2 -D4 n, n=3..11",
                              generator_sha256=sha256(generator.read_bytes()).hexdigest(),
                              input_sha256=sha256(input_path.read_bytes()).hexdigest(),
                              input_graphs=len(input_path.read_bytes().splitlines()))
        else:
            catalogue_path.write_bytes(Path(catalogue).read_bytes())
            generation = dict(mode="cached", input_graphs=None)
        types = catalogue_path.read_text().splitlines()
        if len(types) != len(set(types)):
            raise ValueError("duplicate component record")
        generation["retained_graphs"] = len(types)
        generation["catalogue_sha256"] = sha256(catalogue_path.read_bytes()).hexdigest()
        stages = {}
        current_types = types
        current_path = catalogue_path
        previous_maps = None
        for shape in (2, 1):
            prefix = temporary / f"shape-{shape}"
            roots_path = prefix.with_suffix(".roots")
            profiles_path = prefix.with_suffix(".profiles")
            core_path = prefix.with_suffix(".core")
            maps_path = prefix.with_suffix(".maps")
            retained_path = prefix.with_suffix(".types")
            removals_path = prefix.with_suffix(".removals")
            roots, rooted_types = rooted_input(current_types, shape)
            write_rows(roots_path, roots)
            write_rows(core_path, core_costs(shape))
            with roots_path.open("rb") as source, profiles_path.open("wb") as destination:
                subprocess.run([str(binaries["full-side-profiles"]), str(shape)],
                               stdin=source, stdout=destination, check=True)
            arguments = [str(binaries["pair-supports"]), str(current_path), str(profiles_path),
                         str(core_path), str(shape), str(retained_path), str(maps_path),
                         str(removals_path)]
            if previous_maps is not None:
                extras_path = prefix.with_suffix(".extra")
                write_rows(extras_path, extra_constraints(previous_maps, set(current_types)))
                arguments.append(str(extras_path))
            completed = subprocess.run(arguments, capture_output=True, text=True, check=True)
            stage = parse_report(completed.stdout)
            current_types = retained_path.read_text().splitlines()
            stage["retained_rooted_types"] = sorted(set(current_types) & rooted_types)
            stage["root_input_sha256"] = sha256(roots_path.read_bytes()).hexdigest()
            stage["profiles_sha256"] = sha256(profiles_path.read_bytes()).hexdigest()
            stage["core_sha256"] = sha256(core_path.read_bytes()).hexdigest()
            stage["maps_sha256"] = sha256(maps_path.read_bytes()).hexdigest()
            stage["removed_types_sha256"] = sha256(removals_path.read_bytes()).hexdigest()
            stages[str(shape)] = stage
            current_path = retained_path
            previous_maps = maps_path
            if shape == 2:
                (output_dir / "after-two-edge.g6").write_bytes(retained_path.read_bytes())

        retained = set(current_types)
        maps = labelled_maps(previous_maps, retained)
        final_types_path = output_dir / "types.g6"
        final_maps_path = output_dir / "one-edge-maps.tsv"
        final_types_path.write_text("\n".join(current_types) + "\n")
        final_maps_path.write_text("".join("\t".join(map(str, row)) + "\n" for row in maps))
        report = dict(generation=generation, stages=stages,
                      sources_sha256={name: sha256((HERE / name).read_bytes()).hexdigest()
                                      for name in ("link.hpp", "component-catalogue.cpp",
                                                   "full-side-profiles.cpp", "pair-supports.cpp",
                                                   "verify.py", "expected.json")},
                      final_types=len(current_types), labelled_one_edge_maps=len(maps),
                      final_type_orders=dict(sorted(Counter(map(lambda s: len(decode(s)), current_types)).items())),
                      final_types_sha256=sha256(final_types_path.read_bytes()).hexdigest(),
                      labelled_maps_sha256=sha256(final_maps_path.read_bytes()).hexdigest())
    expected = json.loads((HERE / "expected.json").read_text())
    if report["generation"]["retained_graphs"] != expected["catalogue"]:
        raise ValueError("unexpected component catalogue size")
    if generation["mode"] == "fresh" and generation["input_graphs"] != expected["input_graphs"]:
        raise ValueError("unexpected generated universe")
    for shape in ("2", "1"):
        for key, value in expected["stages"][shape].items():
            if report["stages"][shape][key] != value:
                raise ValueError(f"unexpected shape-{shape} result: {key}")
    if (report["final_types"], report["labelled_one_edge_maps"]) != (93, 636):
        raise ValueError("unexpected final incidence boundary")
    (output_dir / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--geng", type=Path)
    source.add_argument("--catalogue", type=Path,
                        help="replay a supplied catalogue; does not recheck generator completeness")
    parser.add_argument("--output-dir", type=Path, required=True)
    parser.add_argument("--cxx", default=os.environ.get("CXX", "c++"))
    args = parser.parse_args()
    report = run(args.geng, args.output_dir, args.cxx, args.catalogue)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
