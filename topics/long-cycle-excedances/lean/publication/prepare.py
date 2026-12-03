"""Stage the first-split pilot or a composed source closure on stable Lean."""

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
PILOT_ROOT = "AuditLongCycleFirstSplit"
EXTERNAL = {"Mathlib", "Lean", "Std", "Init", "Batteries", "Qq", "Aesop"}
IMPORT = re.compile(r"(?m)^(?:(?:public|meta|private)[ \t]+)*import[ \t]+([^\n]+)")
MODULE = re.compile(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*")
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


def prepare_pilot(workspace):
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
    receipt_data = (first_split / "receipt.json").read_bytes()
    proof_sources = json.loads(receipt_data)["sources"]
    for module, expected in proof_sources.items():
        relative = Path(*module.split(".")).with_suffix(".lean")
        if digest((workspace / relative).read_bytes()) != expected:
            raise ValueError(f"{module} differs from the first-split research receipt")
    print(f"{len(proof_sources)} raw sources match the first-split research receipt")
    return {
        "source_revision": git_commit(),
        "original_research_compiler": common["COMPILER"],
        "original_research_mathlib": common["MATHLIB"],
        "certificate_data": FIRST_SPLIT_DATA,
        "research_receipt_sha256": digest(receipt_data),
    }


def stage_closure(source_tree, workspace, roots):
    modules = {}
    mathlib = set()

    def visit(module):
        if module in modules:
            return
        if not MODULE.fullmatch(module):
            raise ValueError(f"Invalid Lean module {module!r}")
        prefix = module.split(".")[0]
        if prefix in EXTERNAL:
            if prefix == "Mathlib":
                mathlib.add(module)
            return
        relative = Path(*module.split(".")).with_suffix(".lean")
        path = workspace / relative
        original = (source_tree / relative).read_bytes()
        source = original.decode()
        for before, after in RENAMES.items():
            if "." in before:
                pattern = rf"(?<![\w.]){re.escape(before)}(?![\w.])"
            else:
                pattern = rf"\b{before}\b"
            source = re.sub(pattern, after, source)
        path.parent.mkdir(parents=True, exist_ok=True)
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

    for root in roots:
        visit(root)
    return modules, mathlib


def write_config(workspace, modules, mathlib, roots):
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
    targets = [f"+{name}:olean" for name in roots]
    (workspace / "targets.txt").write_text("\n".join(targets) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workspace", type=Path)
    parser.add_argument("--source-tree", type=Path, help="Preassembled, authenticated Lean source tree")
    parser.add_argument("--proof-revision", help="Exact Git commit of the staged proof")
    parser.add_argument("--module", action="append", help="Root module, repeat for each additional root")
    args = parser.parse_args()
    workspace = args.workspace.resolve()
    if args.source_tree is None:
        if args.proof_revision or args.module:
            parser.error("--proof-revision and --module require --source-tree")
        source_tree = workspace
        roots = [PILOT_ROOT]
    else:
        source_tree = args.source_tree.resolve(strict=True)
        if not args.module or not re.fullmatch(r"[0-9a-f]{40}", args.proof_revision or ""):
            parser.error("--source-tree requires --module and an exact --proof-revision")
        if workspace == source_tree or workspace.is_relative_to(source_tree):
            parser.error("Use a build directory outside the source tree")
        roots = args.module
    workspace.mkdir(parents=True)
    metadata = (prepare_pilot(workspace) if args.source_tree is None else
                {"source_revision": args.proof_revision})
    modules, mathlib = stage_closure(source_tree, workspace, roots)
    write_config(workspace, modules, mathlib, roots)
    metadata.update({"staging_revision": git_commit(), "modules": modules})
    (workspace / "sources.json").write_text(json.dumps(metadata, sort_keys=True, indent=2) + "\n")
    print(f"{len(modules)} proof modules and {len(mathlib)} direct mathlib imports")


if __name__ == "__main__":
    main()
