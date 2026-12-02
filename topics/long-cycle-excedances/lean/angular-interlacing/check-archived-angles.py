"""Reproduce the archived angular-placement proofs in a prepared common-pin environment."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEDGER_MODULE = "2b0b8d0424a19058b7a6168812f1c5ad65c60441c69b373d35f2f8c530221d52"
MODULES = {
    "AngularFenceData": set(),
    "AngularPlacementEnvelope": {"phase_cotangent_height_envelope"},
    "ArchivedAngularFences": {"blocks_ok"},
    "AngularPlacementCheck": {"angularFence_sound"},
    "ArchivedAngularPlacement": {"archivedAngularPlacement"},
    "AngularPlacementGeometry": {"original_phase_bracket_of_fences"},
}
AXIOM = re.compile(r"'([^']+)' depends on axioms: \[([^\]]+)\]")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="fresh directory for generated sources and objects")
    parser.add_argument("--mathlib", type=Path, required=True, help="pinned mathlib checkout")
    args = parser.parse_args()
    rev = subprocess.check_output(["git", "-C", args.mathlib, "rev-parse", "HEAD"], text=True).strip()
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if rev != MATHLIB or COMPILER not in version:
        raise ValueError(f"unexpected pins: {version}, mathlib {rev}")
    print(version, "\nmathlib " + rev, flush=True)
    dest = args.output.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    imports = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(dest), *imports])}
    generated = dest / "ArchivedAngularFences.lean"
    subprocess.run([sys.executable, "-B", HERE / "generate-angular-cert.py", generated], check=True)
    if sha256(generated.read_bytes()).hexdigest() != LEDGER_MODULE:
        raise ValueError("generated Lean certificate differs from the verified source")
    for module, declarations in MODULES.items():
        source = dest / (module + ".lean")
        if source != generated:
            shutil.copyfile(HERE / source.name, source)
        print(f"{module} source-sha256={sha256(source.read_bytes()).hexdigest()}", flush=True)
        result = subprocess.run(["lean", "-DwarningAsError=true", "-o", module + ".olean", source.name],
                                cwd=dest, env=env, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        reports = {name.rsplit(".", 1)[-1]: set(x.strip() for x in deps.split(","))
                   for name, deps in AXIOM.findall(result.stdout)}
        if reports.keys() != declarations or any(a - STANDARD for a in reports.values()):
            raise ValueError(f"unexpected axiom reports for {module}: {reports}")
        subprocess.run(["leanchecker", "--verbose", module], cwd=dest, env=env, check=True)
    print("PASS: 12,795 closed angular fences, six module replays, five axiom reports")


if __name__ == "__main__":
    main()
