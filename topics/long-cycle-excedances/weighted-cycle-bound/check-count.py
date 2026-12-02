"""Compile and replay the two-sided weighted-cycle inequality in a pinned Mathlib environment."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import runpy
from shutil import copyfile


HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean"
DRIVER = runpy.run_path(str(LEAN / "angular-interlacing/check.py"))
PINS = runpy.run_path(str(LEAN / "common-pin/check.py"))
QUOTIENT = runpy.run_path(str(LEAN / "pinned-quotient/check.py"))
ROOT = "WeightedCycleBounds"
CHECKED = {"WeightedCycleCount", "BooleanLatticeFlux", "WeightedCycleInduction", "WeightedCycleLower", ROOT}
FINAL = "OpenMathResearch.WeightedCycles.weighted_count_sandwich"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", nargs="?", type=Path)
    parser.add_argument("--mathlib-project", type=Path)
    parser.add_argument("--plan", action="store_true")
    options = parser.parse_args()
    sources = (HERE, *DRIVER["SOURCE_DIRS"])
    ordered, frozen = DRIVER["plan"](ROOT, CHECKED, sources)
    if frozen:
        raise ValueError(f"Unexpected frozen proof imports: {sorted(frozen)}")
    if options.plan:
        for module, (source, data) in ordered.items():
            print(f"{module} {source.relative_to(DRIVER['REPO'])} {sha256(data).hexdigest()}")
        return
    if options.output is None or options.mathlib_project is None:
        parser.error("a fresh output path and a prepared --mathlib-project are required")
    project = options.output.resolve()
    prepared = options.mathlib_project.resolve(strict=True)
    packages = prepared / ".lake/packages"
    run = PINS["run"]
    version = run(prepared, "lake", "env", "lean", "--version", capture=True).strip()
    if PINS["COMPILER"] not in version:
        raise ValueError(f"Unexpected Lean compiler: {version}")
    manifest = (prepared / "lake-manifest.json").read_bytes()
    QUOTIENT["check_digest"](manifest, QUOTIENT["MANIFEST"])
    for package in json.loads(manifest)["packages"]:
        name = package["name"]
        revision = run(prepared, "git", "-C", str(packages / name),
                       "rev-parse", "HEAD", capture=True).strip()
        if revision != package["rev"]:
            raise ValueError(f"Unexpected {name} revision: {revision}")
    print(version, flush=True)
    print(f"Lake manifest sha256={sha256(manifest).hexdigest()}", flush=True)
    print(f"mathlib {PINS['MATHLIB']}", flush=True)

    project.mkdir(parents=True)
    for config in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        copyfile(prepared / config, project / config)
    (project / ".lake").mkdir()
    (project / ".lake/packages").symlink_to(packages, target_is_directory=True)
    DRIVER["compile_closure"](project, ordered, frozen, new=CHECKED, final=FINAL, strict=True)


if __name__ == "__main__":
    main()
