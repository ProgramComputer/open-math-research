"""Rebuild the case split with Lean and replay each named module."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess

from generate_complete import render

HERE = Path(__file__).resolve().parent
COVER = {
    "CompleteAspectCover": ["physical_cutoff_bounds", "complete_aspect_cover"],
    "PhysicalResidualIntervals": ["physical_interval_of_residual", "physical_residual_of_intervals"],
    "PhysicalCutoffCover": ["physical_cover_by_cutoff"],
}
STANDARD = {"propext", "Quot.sound", "Classical.choice"}


def audit(report, names):
    for name in names:
        prefix = re.escape(f"'RepositoryQuotientAudit.{name}' ")
        results = re.findall(prefix + r"(does not depend on any axioms|depends on axioms:\s*\[[^\]]*\])", report)
        if len(results) != 1:
            raise ValueError(f"Expected one axiom report for {name}")
        if results[0].startswith("depends"):
            axioms = set(re.findall(r"[\w.]+", results[0].split("[", 1)[1]))
            if not axioms or not axioms <= STANDARD:
                raise ValueError(f"Unexpected axioms for {name}: {axioms}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="fresh directory for sources and objects")
    parser.add_argument("--adaptive", action="store_true", help="also compare the generated adaptive selector")
    parser.add_argument("--all-cutoffs", action="store_true", help="include the attributed theorems at three through seven")
    parser.add_argument("--original", action="store_true", help="require all original range modules on LEAN_PATH")
    args = parser.parse_args()
    if args.all_cutoffs:
        args.original = True
    output = args.output.resolve()
    output.mkdir(parents=True)
    render(output)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(output), env.get("LEAN_PATH", "")])
    modules = COVER.copy()
    if args.adaptive or args.original:
        modules["AdaptiveThresholdAgreement"] = ["coveredByAdaptive_eq"]
    if args.original:
        modules["OriginalPhysicalResidual"] = ["original_physical_residual"]
        modules["OriginalCompleteAtLeastEight"] = ["original_complete_at_least_eight", "literal_complete_at_least_eight"]
    if args.all_cutoffs:
        modules["OriginalLongCycleExcedance"] = ["original_long_cycle_excedance_conjecture"]
    subprocess.run(["lean", "--version"], check=True)
    for mod, names in modules.items():
        source = mod + ".lean"
        if (HERE / source).exists():
            shutil.copyfile(HERE / source, output / source)
        result = subprocess.run(
            ["lean", "-DwarningAsError=true", "-o", mod + ".olean", source],
            cwd=output, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        print(result.stdout, flush=True)
        result.check_returncode()
        audit(result.stdout, names)
        subprocess.run(["leanchecker", "--verbose", mod], env=env, cwd=output, check=True)
        print(f"kernel_replay_exit=0 {mod}", flush=True)


if __name__ == "__main__":
    main()
