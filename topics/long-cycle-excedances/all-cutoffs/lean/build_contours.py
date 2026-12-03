"""Rebuild the contour ranges with identical versions of every shared module."""
from argparse import ArgumentParser
from pathlib import Path
import runpy
import subprocess

from pack_modules import pack


def plan(topic, projection):
    sine = runpy.run_path(str(topic / "sine-projection/check.py"))
    mid = sine["MID"]
    lower = mid["LOWER_CHECK"]
    companion = topic / "companion-harmonic"
    if projection:
        ordered, frozen = sine["plan"]()
        steps = [(sine["ROOT"], sine["GENERATED"], sine["FINAL"],
                  tuple((topic / "sine-projection" / name, ()) for name in
                        ["generate_slabs.py", "generate_fourier.py", "generate_dispatch.py"]))]
        return sine, ordered, frozen, steps

    ordered, frozen = lower["plan"](True)
    for code, imports in [
        mid["plan"](),
        mid["plan"]("OriginalCompanionBands", {"OriginalCompanionBands"},
                    {"CompanionAllBoxes", "CompanionAspect13Minor", "CompanionAspect14Minor"},
                    (companion,)),
    ]:
        for name, entry in code.items():
            if name in ordered and ordered[name] != entry:
                raise ValueError(f"Inconsistent input for {name}")
            ordered[name] = entry
        frozen.update(imports)
    steps = [
        (lower["COMPLETE_ROOT"], lower["LEDGER"], lower["COMPLETE_FINAL"],
         ((lower["HERE"] / "generate_amplitude.py", ()),)),
        (mid["ROOT"], mid["LEDGER"], mid["FINAL"], ((mid["HERE"] / "generate_ledger.py", ()),)),
        ("OriginalCompanionBands", "CompanionAllBoxes",
         "RepositoryQuotientAudit.original_companion_aspect14_interlacing",
         ((companion / "generate_ledger.py", ()),)),
    ]
    return sine, ordered, frozen, steps


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("topic", type=Path)
    parser.add_argument("project", type=Path)
    parser.add_argument("--projection", action="store_true")
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--imports", type=Path)
    parser.add_argument("--upstream", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    topic = args.topic.resolve()
    project = args.project.resolve()
    sine, ordered, frozen, steps = plan(topic, args.projection)
    base = sine["BASE"]
    common = runpy.run_path(str(topic / "lean/common-pin/check.py"))
    generate = runpy.run_path(str(topic / "aspect-20/middle/two-circles/check-original.py"))
    roots = {step[0] for step in steps}
    front = {name: item for name, item in ordered.items() if name not in roots}
    for name, (_, data) in front.items():
        if roots.intersection(base["imports"](data)):
            raise ValueError(f"Premature use of generated contour theorem in {name}")
    print("Before certificates:", len(front), "frozen:", len(frozen), "targets:", sorted(roots), flush=True)
    if args.plan:
        return

    base["start"](project, args.imports, common)
    if args.upstream:
        sine["reuse_verified_upstream"](project, args.upstream, ordered)
    if args.projection:
        checked = sine["CHECKED"]
        final = "RepositoryQuotientAudit.projection_fourier_box"
    else:
        checked = {"LowerAspect13Box", "LowerAspect13Contour", "MidAspectContour", "CompanionRadial"}
        final = sine["MID"]["PRE_FINAL"]
    base["compile_closure"](project, front, frozen, new=checked, final=final,
                            strict=True, reuse=bool(args.upstream))
    completed = set()
    generated = []
    for root, ledger, final, generators in steps:
        generate["compile_generated"](project, common, args.jobs, generated_root=ledger, generators=generators)
        folder = project / ("generated-" + root)
        (project / "generated-amplitude").rename(folder)
        generated.append(folder)
        completed.add(root)
        subset = {name: item for name, item in ordered.items() if name not in roots or name in completed}
        base["compile_closure"](project, subset, frozen, new={root}, final=final, strict=True, reuse=True)
    subprocess.run(["git", "rev-parse", "HEAD"], cwd=topic, check=True)
    pack(project, roots, generated, project.parent / "contours.tar.gz")


if __name__ == "__main__":
    main()
