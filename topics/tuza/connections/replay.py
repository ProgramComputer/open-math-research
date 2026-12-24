"""Replay the finite computations in the Tuza research map.

Usage: python3 -B replay.py [--graph9 path/to/graph9.g6]
See checks.md for the roles and limits of the computations.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from subprocess import check_output, run
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
GRAPH9 = "839f67ecc73b1f539128694badebe27adf4f0fb1ee6d0663b7ad9868100d5123"


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def replay(source, *markers, args=(), data=b""):
    print(f"Running {source}", flush=True)
    if source.endswith(".py"):
        command = [sys.executable, "-I", "-B", source, *args]
    else:
        binary = output / Path(source).stem
        run(["c++", "-std=c++17", "-O3", source, "-o", binary], cwd=ROOT, check=True)
        command = [binary]
    result = check_output(command, cwd=ROOT, input=data).decode()
    for marker in markers:
        check(marker in result, f"{source} missing {marker!r} in output {result!r}")
    print(result.strip(), flush=True)


def main(graph9):
    replay("algebra/check.py", "32768", "270336", "169536", "nested pair and singleton 15 7 8")
    replay("coding/check.py", "exceptional squares 3", "old graphs 3175",
           "fixed-cover obstruction (nu,tau) (4, 4)", "nonmatching pairs 8577")
    replay("coding/nonmatching.py", "986785 nonmatching pairs")
    replay("duality/check.py", "[1, 2, 3] 0 0")
    replay("geometry/check.py", "PASS 5859 finite pairs, 62 affine tails")
    replay("polyhedral/obstruction.py", "restored 6 8")
    replay("probability/verify.py", "clock laws checked", "(12, 8, 2, 4, 4)")
    replay("probability/rectangles.py", "140/200 to 200/200")
    replay("probability/cover.cpp", "21031 10 1581910")
    replay("probability/indep.cpp", "8148 rectangles, depth 10")
    replay("probability/recalc.py", "Exact scalar checks passed.")
    replay("spectral/verify.py", "q=11:", "729 possibilities")
    replay("topology/proper.py", "total candidate graphs 6527")
    replay("topology/local.cpp", "2650284 474266 51162 9173")
    replay("topology/verify.py", "Z cover, eta 9 4", "[2650284, 474266]", "[51162, 9173]")
    replay("statistical/derivatives.py", "7 2097152 labeled graphs passed",
           "142000/209561 versus 40/63", args=("7",))
    if graph9 is None:
        print("PASS for self-contained checks. Optional graph6 scans skipped.")
        return
    data = graph9.read_bytes()
    check(sha256(data).hexdigest() == GRAPH9, "Unexpected graph9.g6 digest")
    replay("polyhedral/test.cpp", "all=274668 triangle support=65248 tight=7",
           "tests=63 failures=0,24", "tests=160 failures=0,73",
           "tests=137 failures=0,42", "tests=75 failures=0,20", data=data)
    replay("polyhedral/find.cpp", "HCZLf~} 6 7 terminals 3,1 common neighbors 2", data=data)
    print("PASS for self-contained checks and both graph6 scans.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graph9", type=Path, help="also run both scans on McKay's graph9.g6")
    options = parser.parse_args()
    with TemporaryDirectory() as folder:
        output = Path(folder)
        main(options.graph9)
