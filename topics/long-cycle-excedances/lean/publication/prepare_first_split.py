"""Stage the common-pin first-split proof for a source build on stable Lean."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import shutil
import subprocess


HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
REPO = HERE.parents[3]
PUBLICATION = REPO / "shared/lean/publication"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
FIRST_SPLIT_DATA = "3dd81b6b8f6ca7c613ba5fdd47937189588f78b268fbda32ed24bf7102a59040"
ROOTS = ("AuditLongCycleFirstSplit",)
EXTERNAL = {"Mathlib", "Lean", "Std", "Init", "Batteries", "Qq", "Aesop"}
IMPORT = re.compile(r"(?m)^(?:(?:public|meta|private)[ \t]+)*import[ \t]+([^\n]+)")
RENAMES = {
    "Mathlib.Data.Real.Pi.Bounds": "Mathlib.Analysis.Real.Pi.Bounds",
    "Mathlib.Combinatorics.Enumerative.Catalan": "Mathlib.Combinatorics.Enumerative.Catalan.Basic",
    "finset_sum_coeff": "finsetSum_coeff",
    "eval_finset_sum": "eval_finsetSum",
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_commit():
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=REPO, text=True).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workspace", type=Path)
    args = parser.parse_args()
    workspace = args.workspace.resolve()
    workspace.mkdir(parents=True)
    common = runpy.run_path(str(LEAN / "common-pin/check.py"))
    common["prepare"](workspace)
    first_split = LEAN / "early-first-split"
    if digest((first_split / "first-split.jsonl").read_bytes()) != FIRST_SPLIT_DATA:
        raise ValueError("Unexpected first-split certificate data")
    shutil.copyfile(first_split / "RepositoryThroughFirstSplit.lean",
                    workspace / "RepositoryThroughFirstSplit.lean")
    shutil.copyfile(LEAN / "early-sector/RepositoryEarlySector.lean",
                    workspace / "RepositoryEarlySector.lean")
    shutil.copyfile(LEAN / "all-large-sizes/LiteralCycleLengthStatement.lean",
                    workspace / "LiteralCycleLengthStatement.lean")
    shutil.copyfile(HERE / "AuditLongCycleFirstSplit.lean", workspace / "AuditLongCycleFirstSplit.lean")
    runpy.run_path(str(first_split / "emit.py"))["emit_cases"](workspace)
    modules = {}
    mathlib = set()

    def visit(module):
        if module in modules:
            return
        prefix = module.split(".")[0]
        if prefix in EXTERNAL:
            if prefix == "Mathlib":
                mathlib.add(module)
            return
        path = workspace / Path(*module.split(".")).with_suffix(".lean")
        original = path.read_bytes()
        source = original.decode()
        for before, after in RENAMES.items():
            source = re.sub(rf"(?<![\w.]){re.escape(before)}(?![\w.])", after, source)
        path.write_text(source)
        patch = HERE / "ports" / f"{module}.patch"
        if patch.is_file():
            subprocess.run(["patch", "--batch", "--forward", "--fuzz=0", "--silent",
                            str(path), str(patch)], check=True)
        staged = path.read_bytes()
        modules[module] = {"path": str(path.relative_to(workspace)),
                           "input_sha256": digest(original), "staged_sha256": digest(staged)}
        if patch.is_file():
            modules[module]["patch_sha256"] = digest(patch.read_bytes())
        for line in IMPORT.findall(staged.decode()):
            for dep in line.partition("--")[0].split():
                visit(dep)

    for root in ROOTS:
        visit(root)
    staged_libraries = sorted({name.split(".")[0] for name in modules})
    config = ['name = "long_cycle_stable_audit"', 'version = "0.1.0"', "",
              "[[require]]", 'name = "mathlib"', 'scope = "leanprover-community"',
              'git = "https://github.com/leanprover-community/mathlib4.git"', f'rev = "{MATHLIB}"']
    for name in staged_libraries:
        config.extend(["", "[[lean_lib]]", f'name = "{name}"'])
    (workspace / "lakefile.toml").write_text("\n".join(config) + "\n")
    for pin in ("lean-toolchain", "lake-manifest.json"):
        shutil.copyfile(PUBLICATION / pin, workspace / pin)
    (workspace / "cache-imports.txt").write_text("\n".join(sorted(mathlib)) + "\n")
    (workspace / "targets.txt").write_text("\n".join(ROOTS) + "\n")
    metadata = {"source_revision": git_commit(), "original_research_compiler": common["COMPILER"],
                "original_research_mathlib": common["MATHLIB"], "certificate_data": FIRST_SPLIT_DATA,
                "modules": modules}
    (workspace / "sources.json").write_text(json.dumps(metadata, sort_keys=True, indent=2) + "\n")
    print(f"{len(modules)} proof modules and {len(mathlib)} direct mathlib imports")


if __name__ == "__main__":
    main()
