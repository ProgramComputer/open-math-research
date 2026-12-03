"""Build and replay the three original interlacing theorems from the mixed angle partitions."""
from argparse import ArgumentParser
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean"
MID = runpy.run_path(str(HERE.parent / "mid-aspect-15/check.py"))
BASE = MID["BASE"]
CHECKED = {
    "FourierSineProjection", "OriginalCenteredProjection", "UnshiftedPhase", "OriginalPrincipalProjection",
    "OriginalFourierSineDeterminant", "ProjectionBoxGeometry", "ProjectionNumericCap",
    "ProjectionFourierBox", "LowerAspect13Box", "LowerAspect13Trace", "OriginalProjectionInterlacing",
}
ROOT = "OriginalProjectionRanges"
GENERATED = "ProjectionAllDispatch"
ROOTS = ("ProjectionFourierBox", "LowerAspect13Box", "ProjectionBoxLeaves", "OccupationSplitArithmetic", ROOT)
FINAL = "RepositoryQuotientAudit.original_projection12_interlacing"


def plan():
    ordered = {}
    frozen = set()
    repo = BASE["REPO"]
    paths = subprocess.check_output(
        ["git", "ls-files", "-z", "topics/long-cycle-excedances/**/*.lean"], cwd=repo
    ).decode().split("\0")
    dirs = tuple(dict.fromkeys((*BASE["SOURCE_DIRS"], *(repo / Path(path).parent for path in paths if path))))
    for root in ROOTS:
        code, imports = BASE["plan"](root, {root}, dirs, provided={GENERATED})
        ordered.update(code)
        frozen.update(imports)
    if missing := CHECKED - ordered.keys():
        raise ValueError(f"Unplanned proof modules {missing}")
    MID["WIDE"]["apply_fourier_ports"](ordered)
    return ordered, frozen


def reuse_verified_upstream(project, archive, ordered):
    """Retain only byte-identical modules whose tracked imports were all retained."""
    marked = runpy.run_path(str(HERE.parent / "marked-regular-cutoff/verify_lean.py"))
    marked["restore_upstream"](project, archive)
    objects = project / ".lake/build/lib/lean"
    retained = set()
    with TemporaryDirectory() as temp:
        staging = Path(temp)
        for name, (_, data) in ordered.items():
            target = Path(BASE["module_filename"](name))
            obj = objects / target.with_suffix(".olean")
            if not obj.is_file():
                continue
            imports = set(BASE["imports"](data)) & ordered.keys()
            if name not in CHECKED and imports <= retained:
                previous = project / target
                expected = BASE["stage"](staging, name, data)
                if previous.is_file() and previous.read_bytes() == expected.read_bytes():
                    retained.add(name)
                    continue
            obj.unlink()
    print(f"Retained {len(retained)} unchanged modules with unchanged imports", flush=True)

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, nargs="?")
    parser.add_argument("--retained-imports", type=Path)
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--verified-upstream", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    ordered, frozen = plan()
    if args.plan:
        print("Tracked modules:", " ".join(ordered))
        print("Generated module:", GENERATED)
        print("Pinned import modules:", " ".join(sorted(frozen)))
        return
    if args.project is None or args.jobs < 1:
        parser.error("supply a fresh project directory and a positive job count")
    project = args.project.resolve()
    archive = args.retained_imports.resolve(strict=True) if args.retained_imports else None
    common = runpy.run_path(str(LEAN / "common-pin/check.py"))
    BASE["start"](project, archive, common)
    if args.verified_upstream:
        reuse_verified_upstream(project, args.verified_upstream.resolve(strict=True), ordered)
    front = {name: entry for name, entry in ordered.items() if name != ROOT}
    BASE["compile_closure"](project, front, frozen, new=CHECKED,
                            final="RepositoryQuotientAudit.projection_fourier_box", strict=True, reuse=bool(args.verified_upstream))
    # These files place audited declarations in a nested ProjectionBox namespace.
    for name in ("ProjectionPartition", "ProjectionBoxLeaves"):
        common["run"](project, "lake", "env", "leanchecker", "--verbose", name)
        print(f"kernel_replay_exit=0 {name}", flush=True)
    generator = runpy.run_path(str(HERE.parent / "aspect-20/middle/two-circles/check-original.py"))
    generator["compile_generated"](
        project, common, args.jobs, generated_root=GENERATED,
        generators=((HERE / "generate_slabs.py", ()), (HERE / "generate_fourier.py", ()),
                    (HERE / "generate_dispatch.py", ())),
    )
    # Every imported original and generated module has now been compiled in this project.
    BASE["compile_closure"](project, ordered, frozen, new={ROOT}, final=FINAL, reuse=True, strict=True)


if __name__ == "__main__":
    main()
