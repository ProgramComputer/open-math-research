"""Check the finite binomial grids and the original consecutive-row coefficient bounds."""
import argparse
from hashlib import sha256
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean"
BASE = runpy.run_path(str(LEAN / "angular-interlacing/check.py"))
ROOT = "OriginalFiniteIncrements"
CHECKED = {ROOT, "GridBudgetTransfer", "GridLaterBudgets", "GridCoverage", "CoveredRanges",
           "EndpointArithmetic", "GridColorIncrement", "GridNormalization", "BinomialMixtureContraction"}
FINAL = "RepositoryQuotientAudit.original_finite_relative_step"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", nargs="?", type=Path)
    parser.add_argument("--retained-imports", type=Path)
    parser.add_argument("--plan", action="store_true")
    args = parser.parse_args()
    for generator, module in (("emit_lean.py", "CheckedEndpoints"), ("emit_coverage.py", "CoveredRanges")):
        generated = subprocess.check_output([sys.executable, str(HERE / generator)])
        if generated != (HERE / (module + ".lean")).read_bytes():
            raise ValueError(f"Tracked {module} differs from the certificate generator")
    ordered, frozen = BASE["plan"](ROOT, CHECKED, (HERE, *BASE["SOURCE_DIRS"]))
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
    # The certificate is constructive. Check its empty axiom report explicitly.
    report = common["run"](project, "lake", "env", "lean", "-DwarningAsError=true",
                           "CheckedEndpoints.lean", capture=True)
    expected = "'OpenMathResearch.FiniteIncrement.checkedEndpoints' does not depend on any axioms"
    if expected not in report.splitlines():
        raise RuntimeError(f"Unexpected integer-certificate axiom report: {report}")
    print(expected, flush=True)
    common["run"](project, "lake", "env", "leanchecker", "--verbose", "CheckedEndpoints")
    print("kernel_replay_exit=0 CheckedEndpoints", flush=True)


if __name__ == "__main__":
    main()
