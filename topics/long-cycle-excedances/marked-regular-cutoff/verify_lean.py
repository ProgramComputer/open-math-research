"""Compile and replay the transfer from a rational slab to the original roots."""
from hashlib import sha256
from pathlib import Path
import json
import re
import runpy
import tarfile
import zipfile

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean"
AUDIT = runpy.run_path(str(LEAN / "fourier-wide-interlacing" / "check.py"))
ROOT = "MarkedCutoffInputs"
MODULES = {
    "AtomDegree",
    "DegreeSensitiveMark",
    "FirstRegularBin",
    "MarkedCutoffInputs",
    "MarkedRegular",
    "OccupationAtom",
    "OccupationAtomCost",
    "OccupationBin",
    "OccupationCostFold",
    "OccupationCosts",
    "OccupationCutoffLoss",
    "OccupationDeterminant",
    "OccupationGeometry",
    "OccupationHead",
    "OccupationHeadBin",
    "OccupationHeadCenter",
    "OccupationHeadInsertion",
    "OccupationInstance",
    "OccupationKernel",
    "OccupationLinear",
    "OccupationMarkBinTick",
    "OccupationMarkedBin",
    "OccupationMarkedStar",
    "OccupationOmittedRow",
    "OccupationParameters",
    "OccupationPhaseEntrance",
    "OccupationPhysicalEntrance",
    "OccupationPrincipal",
    "OccupationResidual",
    "OccupationRow",
    "OccupationSlabBridge",
    "OccupationSlabOmitted",
    "OccupationSlabSum",
    "OccupationSlabTable",
    "OccupationSlabWeights",
    "OccupationStar",
    "OccupationSumJoin",
    "OccupationTail",
    "OccupationUniform",
    "OccupationUniformMark",
    "OccupationValue",
    "OriginalMarkedMass",
    "OriginalOccupationDeterminant",
    "OriginalOccupationInterlacing",
    "OriginalOccupationPhaseWindow",
    "WeightedOccupation",
}

def restore_upstream(project, archive):
    expected = "772dce75c7bfd651802fda59c2dbd73e303966ddb1eac4b7443745945ac26b8d"
    if sha256(archive.read_bytes()).hexdigest() != expected:
        raise ValueError("Unexpected upstream archive from Actions run 46996980704")
    objects = project / ".lake/build/lib/lean"
    checks = {}
    manifest = None
    with zipfile.ZipFile(archive) as outer:
        if outer.namelist() != ["marked-upstream.tar.gz"]:
            raise ValueError("Unexpected upstream container")
        with outer.open("marked-upstream.tar.gz") as inner, tarfile.open(fileobj=inner, mode="r|gz") as files:
            for entry in files:
                if not entry.isfile() or not re.fullmatch(r"\w+\.(?:o?lean)|upstream-hashes\.json", entry.name):
                    raise ValueError(f"Unexpected upstream member {entry.name}")
                data = files.extractfile(entry).read()
                if entry.name == "upstream-hashes.json":
                    if manifest is not None:
                        raise ValueError("Repeated upstream manifest")
                    manifest = json.loads(data)
                    continue
                name = Path(entry.name)
                if name.stem in MODULES or entry.name in checks:
                    raise ValueError(f"Unexpected cached local or duplicate module {entry.name}")
                checks[entry.name] = sha256(data).hexdigest()
                target = project if name.suffix == ".lean" else objects
                (target / name).write_bytes(data)
    if checks != manifest:
        raise ValueError("Upstream manifest mismatch")
    print(f"Authenticated {len(checks)//2} upstream source/object pairs", flush=True)


if __name__ == "__main__":
    paths = (HERE, HERE / "arithmetic", LEAN / "all-sizes-high-cutoff", LEAN / "finite-halfaxis",
             HERE.parent / "small-row-windows", HERE.parent / "finite-increment-grid",
             HERE.parent / "finite-suppression", HERE.parent / "weighted-cycle-bound")
    AUDIT["main"](ROOT, MODULES, "RepositoryQuotientAudit.original_occupation_interlacing", paths, restore_upstream)
