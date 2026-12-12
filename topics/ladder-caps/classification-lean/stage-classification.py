#!/usr/bin/env python3
"""Add the classification statement and published positive inputs to a Lean build."""
import argparse
import json
import re
import shutil
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("repo", type=Path, help="repository checkout containing the published positive results")
parser.add_argument("out", type=Path, help="staging directory that will also receive the negative proof")
parser.add_argument("--pin-dir", type=Path,
                    help="directory with lean-toolchain and lake-manifest.json for a research build")
args = parser.parse_args()
src = Path(__file__).resolve().parent
repo = args.repo.resolve()
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=True)
shared = repo / "shared/lean"
pub = shared / "publication"
pin = args.pin_dir.resolve() if args.pin_dir else pub

def stage(path, dest=None, transform=None):
    target = out / (dest or path.name)
    target.parent.mkdir(parents=True, exist_ok=True)
    if transform is None:
        shutil.copyfile(path, target)
    else:
        target.write_text(transform(path.read_text()))

def stage_family(topic, module_names=None, module_prefix="", namespace=None):
    root = repo / "topics" / topic / "lean"
    paths = (sorted(root.glob("*.lean")) if module_names is None
             else [root / (module + ".lean") for module in module_names])
    for path in paths:
        def transform(source):
            if namespace:
                source = re.sub(r"\bLadder\b", namespace, source)
                source = re.sub(r"(?m)^import (Ladder\w+)$", rf"import {module_prefix}\1", source)
            if topic == "ladder-five":
                source = re.sub(r"(?m)^import Radix$", f"import {topic[7:].title()}Radix", source)
            return source
        prefix = module_prefix
        if topic == "ladder-five" and path.stem == "Radix":
            prefix = "Five"
        stage(path, prefix + path.name, transform)

for module in ("AlternatingSignRoots", "OrientedNegativeInterlace"):
    filename = module + ".lean"
    stage(shared / "OpenMathResearch" / filename, "OpenMathResearch/" + filename)
    patch = pub / "ports" / ("OpenMathResearch." + module + ".patch")
    subprocess.run(["patch", "--silent", str(out / "OpenMathResearch" / filename), str(patch)],
                   cwd=out, check=True)
staged_alternating = out / "OpenMathResearch/AlternatingSignRoots.lean"
staged_alternating.write_text(staged_alternating.read_text().replace(
    "\ntheorem opposite_signs ", "\nprivate theorem opposite_signs "))
stage(shared / "Endpoint.lean")
stage_family("ladder-one")
shared_ladder = ["LadderData", "LadderRoots", "LadderPositive", "LadderProps", "LadderBoundary",
                 "LadderFinite", "LadderOrbit", "LadderPoly", "LadderShift"]
stage_family("ladder-two", [m for m in shared_ladder if m != "LadderRoots"],
             "CapTwo", "CapTwoLadder")
stage_family("ladder-three", shared_ladder)
stage_family("ladder-four")
stage_family("ladder-five")
stage_family("ladder-six", ["SixConnectivity", "SixGraph", "SixGrid", "SixGrow", "SixInsert",
                           "SixLaguerre", "SixObserve", "SixParts", "SixState", "SixStatement",
                           "SixSum", "SixTransfer", "SixUnion", "SixWeight"])
for name in ("Cap2Observations", "Cap3Observations", "CapClassificationStatement",
             "CapClassificationGlue", "CapClassificationPositive", "CapClassification",
             "CapClassificationIntended", "CapClassificationCompare",
             "CapAggregateFinal", "CapFinalClassification"):
    stage(src / (name + ".lean"))
for name in ("lean-toolchain", "lake-manifest.json"):
    if (out / name).resolve() != (pin / name).resolve():
        stage(pin / name)
mathlib = next(pkg for pkg in json.loads((out / "lake-manifest.json").read_text())["packages"]
               if pkg["name"] == "mathlib")
lakefile = ['name = "finite_ladder_caps"', 'version = "0.1.0"', "",
            "[[require]]", 'name = "mathlib"', 'scope = "leanprover-community"',
            f'git = "{mathlib["url"]}"', f'rev = "{mathlib["rev"]}"', "",
            "[[lean_lib]]", 'name = "OpenMathResearch"', 'globs = ["OpenMathResearch.+"]', ""]
for extra in sorted(out.glob("*.lean")):
    lakefile.extend(["[[lean_lib]]", f'name = "{extra.stem}"', ""])
(out / "lakefile.toml").write_text("\n".join(lakefile))
