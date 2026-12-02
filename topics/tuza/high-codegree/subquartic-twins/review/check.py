"""Fresh subquartic census, independent flow reconstruction, direct reductions.

Usage: python3 check.py --geng /absolute/path/to/geng
The default run writes only temporary files and prints its report.
The producer's code, witnesses, summary and failures are not inputs.
"""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
import tempfile
import time

PAIRS = tuple((a, b) for b in range(1, 10) for a in range(b))
ROOT = Path(__file__).resolve().parent


def demand(condition, message):
    if not condition:
        raise RuntimeError(message)


def common_graph(record):
    demand(len(record) == 9 and record[0] == "I", "bad graph6")
    data = [ord(c) - 63 for c in record[1:]]
    demand(all(0 <= v <= 63 for v in data), "bad graph6 byte")
    return {edge for i, edge in enumerate(PAIRS)
            if data[i // 6] & (1 << (5 - i % 6))}


def matching(mask):
    demand(0 <= mask < 2**45, "matching mask out of bounds")
    return {e for i, e in enumerate(PAIRS) if mask & (1 << i)}


def verify(record, zmask, firstmask, secondmask):
    h = common_graph(record)
    degrees = [sum(v in e for e in h) for v in range(10)]
    demand(max(degrees) <= 4, "not subquartic")
    demand(0 <= zmask < 1024, "deletion mask out of bounds")
    z = {v for v in range(10) if zmask & (1 << v)}
    colors = (matching(firstmask), matching(secondmask))
    demand(not colors[0] & colors[1], "matchings share an edge")
    for m in colors:
        ends = [v for edge in m for v in edge]
        demand(len(ends) == len(set(ends)), "not a matching")
        demand(m <= h and not (set(ends) & z), "invalid residual matching")
    if h:
        demand(1 <= len(z) <= 2, "nonempty graph deletion size")
        anchor = min(z)
    else:
        demand(not z and not any(colors), "empty graph encoding")
        anchor = 0

    # Centers are 10 and 11 here, unlike the producer's shifted convention.
    graph = h | {(10, 11)} | {(v, u) for v in range(10) for u in (10, 11)}
    packing = [(anchor, 10, 11)]
    packing += [tuple(sorted((a, b, u))) for u, m in zip((10, 11), colors)
                for a, b in m]
    cover = {(10, 11)} | {(v, u) for v in z for u in (10, 11)}
    cover |= {e for e in h if not (set(e) & z)}
    used = set()
    for triangle in packing:
        boundary = set(combinations(triangle, 2))
        demand(boundary <= graph, "packed nontriangle")
        demand(not boundary & used, "packing edge collision")
        used |= boundary
    demand(cover <= graph, "cover nonedge")
    demand(len(cover) <= 2 * len(packing), "budget failure")
    demand({e for e in used if max(e) < 10} <= cover,
           "packed edge outside centers not deleted")
    # Enumerate actual triangles using either marked vertex, directly.
    for triangle in combinations(range(12), 3):
        if max(triangle) < 10:
            continue
        boundary = set(combinations(triangle, 2))
        if boundary <= graph:
            demand(bool(boundary & cover), "uncovered marked triangle")
    lemma46 = any(all(sum(v in e and w not in e for e in h) <= 2
                      for v in range(10) if v != w) for w in range(10))
    return len(z), lemma46, len(h), 2 * len(packing) - len(cover)


def replay(geng, directory):
    started = time.monotonic()
    exe = directory / "reconstruct"
    subprocess.run(["c++", "-std=c++17", "-O3", str(ROOT / "reconstruct.cpp"),
                    "-o", str(exe)], check=True)
    catalogue = directory / "generated.g6"
    command = [str(geng), "-q", "-D4", "10"]
    with catalogue.open("wb") as output:
        subprocess.run(command, stdout=output, check=True)
    records = catalogue.read_text().splitlines()
    demand(len(records) == 108376 and len(set(records)) == len(records),
           "unexpected graph universe or duplicates")
    witnesses = directory / "reconstructed.tsv"
    with catalogue.open("rb") as source, witnesses.open("wb") as target:
        subprocess.run([str(exe)], stdin=source, stdout=target, check=True)
    lines = witnesses.read_text().splitlines()
    demand(len(lines) == len(records), "incomplete reconstruction")
    counts, hist_edges, hist_slack = Counter(), Counter(), Counter()
    for expected, line in zip(records, lines):
        record, z, a, b = line.split()
        demand(record == expected, "catalogue/certificate order mismatch")
        size, old, edges, slack = verify(record, int(z), int(a), int(b))
        counts[f"Z_size_{size}"] += 1
        counts["lemma46" if old else "beyond_lemma46"] += 1
        hist_edges[edges] += 1
        hist_slack[slack] += 1
    result = dict(
        verdict="pass", scope="all ten-vertex common graphs of maximum degree four",
        reconstruction="bipartite degree-two maximum flows over vertex cuts",
        generated_graphs=len(records), checked_reductions=len(lines),
        counts=dict(sorted(counts.items())),
        edge_histogram=dict(sorted(hist_edges.items())),
        credit_slack_histogram=dict(sorted(hist_slack.items())),
        generator_command=command,
        generator_sha256=sha256(geng.read_bytes()).hexdigest(),
        catalogue_sha256=sha256(catalogue.read_bytes()).hexdigest(),
        reconstructed_witness_sha256=sha256(witnesses.read_bytes()).hexdigest(),
        source_sha256={p.name: sha256(p.read_bytes()).hexdigest()
                       for p in (ROOT / "check.py", ROOT / "reconstruct.cpp")},
        elapsed_seconds=round(time.monotonic() - started, 3),
        formal_verification="none; no Lean or Rocq proof")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--geng", type=Path, required=True)
    parser.add_argument("--work-dir", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.work_dir:
        args.work_dir.mkdir(parents=True, exist_ok=True)
        result = replay(args.geng.resolve(), args.work_dir.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="tuza-twin-review-") as directory:
            result = replay(args.geng.resolve(), Path(directory))
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
