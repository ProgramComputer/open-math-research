#!/usr/bin/env python3
"""Build the full ladder statement using checked objects in the same staging directory."""
import argparse
import os
import re
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("staging", type=Path)
parser.add_argument("modules", nargs="*", default=["CapFinalClassification"])
args = parser.parse_args()
stage = args.staging.resolve()
objects = stage / ".lake/build/lib/lean"
environment = os.environ.copy()
environment.setdefault("LEAN_NUM_THREADS", "1")
visited = set()


def build(module):
    if module in visited:
        return
    visited.add(module)
    path = Path(*module.split("."))
    source = (stage / path).with_suffix(".lean")
    target = (objects / path).with_suffix(".olean")
    if target.exists() or not source.exists():
        return
    for dependency in re.findall(
        r"(?m)^(?:(?:public|private|meta) )?import\s+([\w.]+)", source.read_text()
    ):
        build(dependency)
    target.parent.mkdir(parents=True, exist_ok=True)
    print(f"Building {module}", flush=True)
    subprocess.run(
        ["lake", "env", "lean", "-s", "64000", "-o", str(target), str(source)],
        cwd=stage,
        env=environment,
        check=True,
    )


for module in args.modules:
    if not stage.joinpath(*module.split(".")).with_suffix(".lean").is_file():
        parser.error(f"Missing staged source for {module}")
    build(module)
