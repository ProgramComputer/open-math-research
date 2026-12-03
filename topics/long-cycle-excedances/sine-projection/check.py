"""Compile and replay the Fourier determinant and the geometry of its height boxes."""
from argparse import ArgumentParser
from pathlib import Path
import runpy
import subprocess

HERE=Path(__file__).resolve().parent
LEAN=HERE.parent/"lean"
MID=runpy.run_path(str(HERE.parent/"mid-aspect-15/check.py"))
BASE=MID["BASE"]
NEW={"FourierSineProjection","OriginalCenteredProjection","UnshiftedPhase","OriginalPrincipalProjection",
     "OriginalFourierSineDeterminant","ProjectionBoxGeometry","ProjectionNumericCap",
     "ProjectionFourierBox","LowerAspect13Box","LowerAspect13Trace"}
ROOTS=("ProjectionFourierBox","LowerAspect13Box")
FINAL="RepositoryQuotientAudit.projection_fourier_box"


def plan():
    ordered={}
    frozen=set()
    repo=BASE["REPO"]
    tracked=subprocess.check_output(
        ["git","ls-files","-z","topics/long-cycle-excedances/**/*.lean"],cwd=repo
    ).decode().split("\0")
    dirs=tuple(dict.fromkeys((*BASE["SOURCE_DIRS"],*(repo/Path(path).parent for path in tracked if path))))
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
