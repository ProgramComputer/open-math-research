"""Rebuild the original intermediate interlacing proof and its generated ledger."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MIDDLE = HERE.parent
TOPIC = HERE.parents[2]
LEAN = TOPIC / "lean"
WIDE = runpy.run_path(str(LEAN / "fourier-wide-interlacing/check.py"))
BASE = WIDE["BASE"]
FINAL = "OriginalSmallTwoCircleInterlacing"
FINAL_THEOREM = "RepositoryQuotientAudit.original_small_intermediate_aspect20_interlacing"
GENERATED_ROOT = "RationalAmplitudeAllHeights"


def plan():
    dirs = (
        HERE, MIDDLE / "centered", MIDDLE / "minor-residues",
        TOPIC / "aspect-20/high-exterior", TOPIC / "small-row-windows",
        TOPIC / "finite-suppression", TOPIC / "finite-increment-grid",
        TOPIC / "weighted-cycle-bound", *BASE["SOURCE_DIRS"],
        *(p for p in sorted(LEAN.glob("fourier-*")) if p.is_dir()),
    )
    ordered, frozen = BASE["plan"](FINAL, {FINAL}, dirs, provided={GENERATED_ROOT})
    ledger, ledger_frozen = BASE["plan"]("RationalAmplitudeSelection", set(), dirs)
    ordered = {**ledger, **ordered}
    frozen.update(ledger_frozen)
    WIDE["apply_fourier_ports"](ordered)
    return ordered, frozen


def compile_generated(project, common, jobs, *, generated_root=GENERATED_ROOT, generators=None):
    if generators is None:
        generators = (
            (HERE / "generate_reified_amplitude.py", ()),
            (HERE / "generate_height_blocks.py", ("--links",)),
            (HERE / "generate_amplitude_selection.py", ()),
        )
    generated = project / "generated-amplitude"
    generated.mkdir()
    for script, extra in generators:
        subprocess.run([sys.executable, "-B", str(script), str(generated), *extra], check=True)
    sources = {p.stem: p for p in sorted(generated.glob("*.lean"))}
    if generated_root not in sources:
        raise ValueError(f"Generator did not produce {generated_root}")
    imports = {
        name: set(BASE["imports"](path.read_bytes())) & sources.keys()
        for name, path in sources.items()
    }
    objects = project / ".lake/build/lib/lean"

    def compile_one(name):
        source = sources[name]
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", f"--root={generated}",
             "-o", str(objects / (name + ".olean")), str(source)],
            cwd=project, capture_output=True, text=True,
        )
        return name, result

    with ThreadPoolExecutor(jobs) as workers:
        while imports:
            ready = [name for name, deps in imports.items() if not deps]
            if not ready:
                raise ValueError("Cyclic generated ledger imports")
            for name, result in workers.map(compile_one, ready):
                digest = sha256(sources[name].read_bytes()).hexdigest()
                print(f"Compile generated {name} source-sha256={digest}", flush=True)
                print(result.stdout, end="", flush=True)
                print(result.stderr, end="", flush=True)
                result.check_returncode()
                del imports[name]
            for deps in imports.values():
                deps.difference_update(ready)
    common["run"](project, "lake", "env", "leanchecker", "--verbose", generated_root)
    print(f"kernel_replay_exit=0 {generated_root} ({len(sources)} generated modules)", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, nargs="?")
    parser.add_argument("--retained-imports", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--plan", action="store_true")
    args = parser.parse_args()
    ordered, frozen = plan()
    withheld = {"RationalAmplitudeActual", "OriginalIntermediateTwoCircleInterlacing", FINAL}
    front = {name: data for name, data in ordered.items() if name not in withheld}
    if args.plan:
        print("Tracked pre-ledger modules:", " ".join(front))
        print("Generated ledger:", GENERATED_ROOT)
        print("Tracked post-ledger modules:", " ".join(name for name in ordered if name in withheld))
        print("Frozen imports:", " ".join(sorted(frozen)))
        return
    if args.project is None or args.jobs < 1:
        parser.error("supply a fresh project directory and a positive job count")
    project = args.project.resolve()
    archive = args.retained_imports.resolve(strict=True) if args.retained_imports else None
    common = runpy.run_path(str(LEAN / "common-pin/check.py"))
    BASE["start"](project, archive, common)
    checked = {
        "OriginalIntermediateTwoCircleTrace", "IntermediateScaledTrace",
        "OriginalWideScaledTraceBoundary", "RationalAmplitudeRadial", "RationalAmplitudeSelection",
        "IntermediateMinorGeometry", "RepositoryIntermediateWideMinorSums",
        "RepositoryMediumWideRootTransfer", "SmallWideJoinAngle", "SmallWidePhaseCap",
    }
    BASE["compile_closure"](
        project, front, frozen, new=checked,
        final="RepositoryQuotientAudit.original_scaled_trace_of_circle_budget",
        strict=True,
    )
    # The common declaration reporter handles single-namespace sources.
    # IntermediateMinorArithmetic also has a nested Box namespace.
    common["run"](project, "lake", "env", "leanchecker", "--verbose", "IntermediateMinorArithmetic")
    print("kernel_replay_exit=0 IntermediateMinorArithmetic", flush=True)
    subprocess.run([sys.executable, "-B", str(HERE / "check_small_seam.py")], check=True)
    compile_generated(project, common, args.jobs)
    BASE["compile_closure"](project, ordered, frozen, new=withheld, final=FINAL_THEOREM,
                            reuse=True, strict=True)


if __name__ == "__main__":
    main()
