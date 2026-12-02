"""Replay the original rank, sign, geometry, exterior and high-angle proofs together."""

import argparse
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
TOPIC = LEAN.parent
WINDOWS = runpy.run_path(str(HERE / "check-cutoff13-windows.py"))
WIDE = runpy.run_path(str(LEAN / "fourier-wide-interlacing/check.py"))
SIGNS = WINDOWS["SIGNS"]
CLOSURE = WIDE["BASE"]
NEW = {"OriginalCutoff13Interlacing"}
FINAL = "RepositoryQuotientAudit.original_cutoff13_interlacing"
DIRS = (
    *SIGNS["SOURCE_DIRS"], LEAN / "finite-halfaxis", TOPIC / "small-row-windows",
    TOPIC / "finite-increment-grid", TOPIC / "finite-suppression", TOPIC / "weighted-cycle-bound",
    *(p for p in sorted(LEAN.glob("fourier-*")) if p.is_dir()),
)


def verified_plan(root, checked, provided=()):
    ordered, frozen = CLOSURE["plan"](root, checked, DIRS, provided=provided)
    WIDE["apply_fourier_ports"](ordered)
    return ordered, frozen


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, nargs="?")
    parser.add_argument("--retained-imports", type=Path)
    parser.add_argument("--plan", action="store_true")
    args = parser.parse_args()
    before = verified_plan("Cutoff13Entrance", {"Cutoff13Entrance"})
    after = verified_plan("OriginalCutoff13Interlacing", NEW,
                          provided={"OriginalCutoff13Windows", "Cutoff13ArchiveRanks"})
    if args.plan:
        for ordered, _ in (before, after):
            print("\n".join(ordered))
        return
    if args.project is None:
        parser.error("a fresh project directory is required unless --plan is given")
    project = args.project.resolve()
    archive = args.retained_imports.resolve(strict=True) if args.retained_imports else None
    WINDOWS["check"](project, archive, adaptive=True)
    CLOSURE["compile_closure"](project, *before, new={"Cutoff13Entrance"},
                              final="RepositoryQuotientAudit.cutoff13_entrance_loads", strict=True, reuse=True)
    rank_path = project / "generated-ledger-13" / "Cutoff13ArchiveRanks.lean"
    subprocess.run([sys.executable, "-Bu", str(HERE / "generate-cutoff13-ranks.py"), str(rank_path)], check=True)
    SIGNS["AUDIT"](project, "Cutoff13ArchiveRanks", {"cutoff13_archive_ranks"}, rank_path)
    CLOSURE["compile_closure"](project, *after, new=NEW, final=FINAL, strict=True, reuse=True)


if __name__ == "__main__":
    main()
