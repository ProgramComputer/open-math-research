"""Import authenticated Lean closures and prove the literal all-cutoff statement."""
import argparse
from functools import partial
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

from pack_modules import pack, source_archive
from restore_modules import fetch, restore_bundle
from physical_groups import grouped_roots

HERE = Path(__file__).resolve().parent
TOPIC = HERE.parents[1]
ROOTS = {
    "outer": {"OriginalOuterOccupation", "OriginalSmallTwoCircleInterlacing"},
    "contours": {"OriginalLowerAspect13Interlacing", "OriginalMidAspectInterlacing", "OriginalCompanionBands"},
    "projection": {"OriginalProjectionRanges"},
    "low": {"RepositoryOriginalAllCutoffs"},
    "short": {"OriginalShortComplete"},
    "physical": {"CertifiedPhysicalRows", "AdaptiveLedgerPrefix", "PackedConvolutionSound",
                 "PackedRecurrenceCheck", "PackedRowsParameterized", "RepositoryLedgerGapSigns",
                 *(f"OccupationSlab{i:03d}" for i in range(169, 187))},
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inventory", type=Path)
    parser.add_argument("project", type=Path, help="fresh directory")
    args = parser.parse_args()
    inventory = json.loads(args.inventory.read_text())
    expected = {key: value for key, value in ROOTS.items() if key != "physical"}
    expected.update(grouped_roots())
    if set(inventory["bundles"]) != set(expected):
        raise ValueError("Require all five range closures and four physical groups")
    project = args.project.resolve()
    project.mkdir(parents=True)
    common = runpy.run_path(str(TOPIC / "lean/common-pin/check.py"))
    common["prepare"](project)
    run = common["run"]
    if common["COMPILER"] not in run(project, "lean", "--version", capture=True):
        raise ValueError("Incorrect compiler")
    run(project, "lake", "exe", "cache", "get")
    rev = run(project, "git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD", capture=True).strip()
    if rev != common["MATHLIB"]:
        raise ValueError(f"Incorrect mathlib revision {rev}")
    print("mathlib", rev, flush=True)
    cache = project / "inputs"
    cache.mkdir()
    download = partial(fetch, cache)
    for key, roots in expected.items():
        record = inventory["bundles"][key]
        archive = download(record)
        restore_bundle(project, archive, record["member"], roots)
        archive.unlink()
    literal = TOPIC / "lean/all-large-sizes/LiteralCycleLengthStatement.lean"
    if literal.read_bytes() != (project / literal.name).read_bytes():
        raise ValueError("The literal permutation definition differs from the reviewed source")
    output = project / "complete"
    subprocess.run(["lake", "env", sys.executable, "-Bu", str(HERE / "check_cover.py"),
                    str(output), "--all-cutoffs"], cwd=project, check=True)
    objects = project / ".lake/build/lib/lean"
    for obj in output.glob("*.olean"):
        if (objects / obj.name).exists():
            raise ValueError(f"Unexpected prior object {obj.name}")
        shutil.copyfile(obj, objects / obj.name)
    modules = pack(project, {"OriginalLongCycleExcedance"}, [output], project.parent / "original-all-cutoffs.tar.gz")
    source_archive(project, output, modules, project.parent / "all-cutoff-sources.tar.gz")


if __name__ == "__main__":
    main()
