"""Replay the finite reductions and explicit four-center witnesses."""
import argparse
import json
import os
from itertools import combinations
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "independent-codegree-four"
sys.path.insert(0, str(HERE.parent / "code"))
from link_census import decode_graph6


def link_triangles(record):
    graph = decode_graph6(record)
    triangles = []
    for triple in combinations(range(len(graph)), 3):
        if all(graph[a] >> b & 1 for a, b in combinations(triple, 2)):
            triangles.append(triple)
    for triple in triangles:
        for root in triple:
            common = [v for v in range(len(graph)) if graph[root] >> v & 1]
            if len(common) != 4 or sum(graph[a] >> b & 1 for a, b in combinations(common, 2)) != 1:
                raise ValueError("a clique edge lacks the required one-edge interface")
    return len(triangles)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--geng", type=Path, required=True)
    parser.add_argument("--cxx", default=os.environ.get("CXX", "c++"))
    parser.add_argument("--record", type=Path, help="optional output path for the exact counts")
    args = parser.parse_args()
    geng = str(args.geng.resolve())
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        common = subprocess.check_output([sys.executable, BASE / "verify.py", "--geng", geng,
                                          "--cxx", args.cxx])
        subprocess.run([sys.executable, HERE / "incidence/verify.py", "--geng", geng,
                        "--output-dir", work, "--cxx", args.cxx], check=True,
                       stdout=subprocess.DEVNULL)
        binary = work / "consistency"
        subprocess.run([*shlex.split(args.cxx), "-O3", "-std=c++20",
                        BASE / "compatibility.cpp", "-o", binary], check=True)
        with (work / "types.g6").open() as types:
            result = subprocess.run([binary, "--one-edge-maps", work / "one-edge-maps.tsv"],
                                    stdin=types, capture_output=True, text=True, check=True)
        maps = result.stdout.splitlines()
        survivors = {line.split()[position] for line in maps for position in (0, 2)}
        positive = {s: count for s in sorted(survivors) if (count := link_triangles(s))}
        incidence = json.loads((work / "verification.json").read_text())
    if (len(survivors), len(maps), positive) != (45, 59548, {
            "HCrfbo{": 3, "J?BF@w{u@s?": 1, "J?Bcv@[MVC?": 3}):
        raise ValueError("the triangle-containing domain changed")
    final = json.loads(subprocess.check_output([sys.executable, HERE / "four-centers/check.py"]))
    if (final["site_types"], final["ordered_quadruples"], final["positive_certificates"]) != (17, 83521, 188):
        raise ValueError("the four-center certificate domain changed")
    report = {"independent_neighborhood_representatives": json.loads(common)["checked_certificates"],
              "matching_catalogue": incidence["generation"]["retained_graphs"],
              "post_incidence_types": incidence["final_types"],
              "one_edge_maps": incidence["labelled_one_edge_maps"],
              "three_corner_trace": result.stderr.splitlines(),
              "final_types": len(survivors), "final_maps": len(maps),
              "triangle_containing_links": positive, "four_centers": final}
    data = json.dumps(report, indent=2) + "\n"
    if args.record:
        args.record.write_text(data)
    elif report != json.loads((HERE / "results.json").read_text()):
        raise ValueError("the recorded counts differ")
    print(data, end="")


if __name__ == "__main__":
    main()
