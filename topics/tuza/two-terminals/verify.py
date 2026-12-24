"""Run the three finite checks and compare their reports with the reviewed counts.

The unmodified local search calls a negative local score FAIL. Three such
scores are expected. The global proof treats those blocks separately.
"""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def lines(script):
    result = subprocess.run(
        [sys.executable, "-I", "-B", script],
        cwd=HERE,
        stdout=subprocess.PIPE,
        text=True,
        check=True,
    )
    return result.stdout.splitlines()


def compare(script, actual, expected):
    if actual != expected:
        raise SystemExit(
            f"{script} gave unexpected output.\nExpected {expected!r}\nReceived {actual!r}"
        )


def main():
    # The trailing tuple in a failure line describes one optimizing witness.
    # Only the four parameters and the best score are relevant here.
    rows = [line.split(" (", 1)[0] for line in lines("local.py")]
    compare("local.py", rows, [
        "FAIL 2 2 2 2 -1", "n 2",
        "FAIL 3 3 3 3 -1", "n 3",
        "FAIL 4 4 4 4 -1", "n 4",
        "n 5", "n 6",
    ])
    print("PASS for clique orders 2–6 with exactly three expected local exceptions.")

    compare("direct_check.py", lines("direct_check.py"), [
        "order and [total, tight nonadjacent, tight nonadjacent positive] "
        "for diamond-free J and for a diamond J",
        "2 [2, 1, 0] [0, 0, 0]",
        "3 [8, 4, 0] [0, 0, 0]",
        "4 [64, 25, 0] [0, 0, 0]",
        "5 [1024, 255, 8] [0, 0, 0]",
        "6 [29696, 4133, 331] [3072, 0, 0]",
        "even m cases through n=33 36645",
        "book 2 160",
        "book 3 320",
        "book 4 560",
        "book 5 896",
    ])
    print("PASS for 33,866 graphs, 4,418 tight nonadjacent cases, "
          "1,936 book cases and 36,645 choices of class sizes for even m.")

    compare("glue_check.py", lines("glue_check.py"), [
        "5 200", "6 350", "7 560", "8 840", "9 1200",
    ])
    print("PASS for 3,150 prescribed-edge cases at clique orders 5–9.")


if __name__ == "__main__":
    main()
