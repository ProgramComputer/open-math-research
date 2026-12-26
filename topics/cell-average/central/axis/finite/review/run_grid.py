"""Build and run both m=9 interval checks in a temporary directory."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

with TemporaryDirectory() as out:
    for source, standard in [("../grid.cpp","c++17"),("check_grid.cpp","c++20")]:
        exe = Path(out)/"grid"
        run(["clang++", "-std="+standard, "-O3", "-ffp-contract=off", source, "-o", exe], check=True)
        run([exe], check=True)
