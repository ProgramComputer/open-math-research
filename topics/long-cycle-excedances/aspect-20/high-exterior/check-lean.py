"""Compile ordered exterior roots before the fractional angular sample and replay the finite case."""
import argparse
from hashlib import sha256
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
TOPIC = HERE.parents[1]
LEAN = TOPIC / "lean"
BASE = runpy.run_path(str(LEAN / "angular-interlacing/check.py"))
ROOT = "HighExteriorAudit"
CHECKED = {
    "OriginalHighExterior", "HighAspectSmallLoad", "HighAspectMode", "HighAspectIncrements",
    "HighAspectPhaseCap", "HighAspectFarColor", "OrderedWindowSample", "OriginalOrderedWindows",
    "OriginalFiniteExterior",
}
FINAL = "RepositoryQuotientAudit.original_high_aspect_ordered_exterior"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", nargs="?", type=Path)
    parser.add_argument("--retained-imports", type=Path)
    parser.add_argument("--plan", action="store_true")
    args = parser.parse_args()
    dirs = (HERE, TOPIC / "small-row-windows", TOPIC / "finite-suppression", TOPIC / "finite-increment-grid",
            TOPIC / "weighted-cycle-bound", *BASE["SOURCE_DIRS"])
    ordered, frozen = BASE["plan"](ROOT, CHECKED, dirs)
    if args.plan:
        for module, (source, data) in ordered.items():
            print(f"{module} {source.relative_to(BASE['REPO'])} {sha256(data).hexdigest()}")
        print("Frozen imports:", " ".join(sorted(frozen)))
        return
    if args.project is None:
        parser.error("a fresh project directory is required unless --plan is given")
    project = args.project.resolve()
    archive = args.retained_imports.resolve(strict=True) if args.retained_imports else None
    common = runpy.run_path(str(LEAN / "common-pin/check.py"))
    BASE["start"](project, archive, common)
    BASE["compile_closure"](project, ordered, frozen, new=CHECKED, final=FINAL, strict=True)


if __name__ == "__main__":
    main()
