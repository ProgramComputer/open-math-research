"""Regenerate every common graph and check its explicit twin-pair reduction.

The default run writes only temporary files and prints a compact report.
Use --work-dir to retain inputs/witnesses, or --output to save the report.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
import check_witnesses

HERE = Path(__file__).resolve().parent


def replay(geng, directory, cxx):
    inputs = directory / "common-graphs.g6"
    witnesses = directory / "witnesses.tsv"
    with inputs.open("wb") as destination:
        subprocess.run([str(geng), "-q", "-D4", "10"], stdout=destination, check=True)
    binary = directory / "scan"
    subprocess.run([*shlex.split(cxx), "-std=c++20", "-O3", "-Wall", "-Wextra",
                    "-pedantic", str(HERE / "scan.cpp"), "-o", str(binary)], check=True)
    with inputs.open("rb") as source:
        completed = subprocess.run([str(binary), str(witnesses)], stdin=source,
                                   capture_output=True, check=True)
    if completed.stdout:
        raise RuntimeError("uncovered graph6 inputs")
    actual = [line.split()[0] for line in witnesses.read_text().splitlines()]
    if actual != inputs.read_text().splitlines():
        raise RuntimeError("input/output completeness mismatch")
    report = check_witnesses.verify(witnesses)
    cases = report.pop("two_deleted_vertex_cases")
    report["two_deleted_vertex_graph6"] = [row["graph6"] for row in cases]
    patterns = Counter(tuple(row["degrees"]) for row in cases)
    report["two_deleted_vertex_degree_patterns"] = [
        dict(degrees=list(pattern), graphs=count) for pattern, count in sorted(patterns.items())]
    report["producer_counts"] = completed.stderr.decode().splitlines()
    report["generator_command"] = "geng -q -D4 10"
    report["generator_sha256"] = sha256(geng.read_bytes()).hexdigest()
    report["input_sha256"] = sha256(inputs.read_bytes()).hexdigest()
    report["source_sha256"] = {name: sha256((HERE / name).read_bytes()).hexdigest()
                               for name in ("scan.cpp", "check_witnesses.py", "verify.py")}
    report["formal_verification"] = "none; no Lean or Rocq proof"
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--geng", type=Path, required=True)
    parser.add_argument("--cxx", default="c++")
    parser.add_argument("--work-dir", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.work_dir:
        args.work_dir.mkdir(parents=True, exist_ok=True)
        report = replay(args.geng.resolve(), args.work_dir.resolve(), args.cxx)
    else:
        with tempfile.TemporaryDirectory(prefix="subquartic-twins-") as temporary:
            report = replay(args.geng.resolve(), Path(temporary), args.cxx)
    text = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
