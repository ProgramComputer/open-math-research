"""Regenerate the independent classification in a temporary directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TOPIC = HERE.parent
with TemporaryDirectory(prefix="tuza-twin-review-") as directory:
    work = Path(directory)
    binary = work / "census"
    subprocess.run(["c++", "-O3", "-std=c++20", HERE / "independent.cpp", "-o", binary], check=True)
    with (work / "independent.tsv").open("w") as rows, (work / "residual.txt").open("w") as residual:
        subprocess.run([binary], check=True, stdout=rows, stderr=residual)
    subprocess.run([sys.executable, "-B", HERE / "compare.py", work, TOPIC], check=True)
    subprocess.run([sys.executable, "-B", HERE / "literals.py", TOPIC / "literals.jsonl"], check=True)
