"""Compile and replay the Fourier determinant and the geometry of its height boxes."""
from argparse import ArgumentParser
from pathlib import Path
import runpy

HERE=Path(__file__).resolve().parent
LEAN=HERE.parent/"lean"
MID=runpy.run_path(str(HERE.parent/"mid-aspect-15/check.py"))
BASE=MID["BASE"]
NEW={"FourierSineProjection","OriginalCenteredProjection","UnshiftedPhase","OriginalPrincipalProjection",
     "OriginalFourierSineDeterminant","ProjectionBoxGeometry"}
ROOTS=("OriginalFourierSineDeterminant","ProjectionBoxGeometry")
FINAL="RepositoryQuotientAudit.original_fourier_sine_determinant"


def plan():
    ordered={}
    frozen=set()
    dirs=(HERE,*BASE["SOURCE_DIRS"],*(p for p in sorted(LEAN.glob("fourier-*")) if p.is_dir()))
    for root in ROOTS:
        code,imports=BASE["plan"](root,{root},dirs)
        ordered.update(code)
        frozen.update(imports)
    if NEW - ordered.keys():
        raise ValueError(f"Unplanned proof module(s): {NEW - ordered.keys()}")
    MID["WIDE"]["apply_fourier_ports"](ordered)
    return ordered,frozen


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("project",type=Path,nargs="?")
    parser.add_argument("--retained-imports",type=Path)
    parser.add_argument("--plan",action="store_true")
    args=parser.parse_args()
    ordered,frozen=plan()
    if args.plan:
        print("Tracked modules:"," ".join(ordered))
        print("Pinned import modules:"," ".join(sorted(frozen)))
        return
    if args.project is None:
        parser.error("supply a fresh project directory")
    project=args.project.resolve()
    archive=args.retained_imports.resolve(strict=True) if args.retained_imports else None
    common=runpy.run_path(str(LEAN/"common-pin/check.py"))
    BASE["start"](project,archive,common)
    BASE["compile_closure"](project,ordered,frozen,new=NEW,final=FINAL,strict=True)


if __name__=="__main__":
    main()
