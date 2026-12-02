#!/usr/bin/env python3
"""Check the full cutoff-eight prefix using one common and sixteen proof bundles."""

import argparse
from collections import Counter
from hashlib import file_digest
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PILOT = runpy.run_path(str(HERE / "check.py"))
COMMON = PILOT["FIRST"]["COMMON"]
GENERATOR = runpy.run_path(str(HERE / "generate.py"))
OBJECTS = Path(".lake/build/lib/lean")
GENERATED = Path("generated-cutoff-eight")
LANE_COUNT = 16
FINAL = "CutoffEightFinitePrefix"
THEOREM = "original_strict_and_weak_cutoff8_sizes32_250"
MEMORY_MAX = 10 * 1024**3


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def lane_plan(manifest):
    leaves = {n: [] for n in range(8, 251)}
    for name in manifest["signs"]:
        leaves[int(name[11:14])].append(name)
    lanes = [[] for _ in range(LANE_COUNT)]
    costs = [0] * LANE_COUNT

    def estimated_seconds(n):
        # Insertion and its join, plus each sign leaf and the sign join.
        return 29 + 40 * len(leaves[n]) + (9 if leaves[n] else 0)

    for n in sorted(leaves, key=lambda size: (estimated_seconds(size), size), reverse=True):
        lane = min(range(LANE_COUNT), key=costs.__getitem__)
        lanes[lane].append(n)
        costs[lane] += estimated_seconds(n)
    plan = []
    for branch in lanes:
        modules = []
        for n in sorted(branch):
            modules.extend([f"FiniteStep{n:03d}", f"FiniteStepJoin{n:03d}"])
            modules.extend(leaves[n])
            if leaves[n]:
                modules.append(f"FinitePointJoin{n:03d}")
        plan.append(modules)
    planned = Counter(name for lane in plan for name in lane)
    expected = Counter(manifest["step"] + manifest["signs"] + manifest["stepJoin"] + manifest["pointJoin"])
    if planned != expected or set(expected.values()) != {1}:
        raise ValueError("lane plan does not partition the generated modules")
    if [len(manifest[key]) for key in ("step", "stepJoin", "signs", "pointJoin")] != [243, 243, 481, 219]:
        raise ValueError("unexpected prefix dimensions")
    print(f"lane_seconds_from_pilot={costs}; module_counts={list(map(len, plan))}", flush=True)
    return plan


def generate(project):
    return json.loads(subprocess.check_output(
        [sys.executable, "-B", str(HERE / "generate.py"), str(project / GENERATED), str(PILOT["ARCHIVE"])],
        text=True,
    ))


def bundle(project, directory, name, files):
    directory.mkdir(parents=True, exist_ok=True)
    archive = directory / (name + ".tar.zst")
    subprocess.run(["tar", "-I", "zstd -T2 -3", "-cf", archive, *map(str, files)],
                   cwd=project, check=True)
    (directory / (name + ".sha256")).write_text(digest(archive) + "\n")
    print(f"checkpoint {name} sha256={digest(archive)} bytes={archive.stat().st_size}", flush=True)


def restore(project, directory, name):
    archive = directory / (name + ".tar.zst")
    expected = (directory / (name + ".sha256")).read_text().strip()
    if digest(archive) != expected:
        raise ValueError(f"invalid checkpoint digest for {name}")
    print(f"restored {name} sha256={expected}", flush=True)
    subprocess.run(["tar", "--zstd", "-xf", archive], cwd=project, check=True)


def cgroup_stats():
    if not os.environ.get("CUTOFF_EIGHT_RESOURCE_AUDIT"):
        return None
    relative = next(line.split("::", 1)[1] for line in Path("/proc/self/cgroup").read_text().splitlines()
                    if line.startswith("0::"))
    path = Path("/sys/fs/cgroup") / relative.lstrip("/")
    stats = {key: (path / ("memory." + key)).read_text().strip()
             for key in ("max", "swap.max", "current", "peak", "events")}
    if stats["max"] != str(MEMORY_MAX) or stats["swap.max"] != "0":
        raise RuntimeError(f"unexpected cgroup limits: {stats}")
    return stats


def compile_generated(project, module, audit=(), timeout=180):
    PILOT["build"](project, module, project / GENERATED / (module + ".lean"), set(audit), True, timeout=timeout)


def build_common(project, output, retained):
    PILOT["FIRST"]["check"](project, retained)
    for name in ("ShortInsertion", "SplitHalfAxis", "ArithmeticBlocks"):
        PILOT["build"](project, name, HERE / (name + ".lean"), PILOT["SUPPORT"][name], True)
    manifest = generate(project)
    plan = lane_plan(manifest)
    (project / "prefix-plan.json").write_text(json.dumps(plan))
    for module in [*manifest["data"], "FiniteCutoffEightData"]:
        compile_generated(project, module)
    lakefiles = sorted(path.name for path in project.glob("lakefile.*") if path.is_file())
    if not lakefiles:
        raise ValueError("missing Lake configuration")
    bundle(project, output, "common", [OBJECTS, GENERATED, Path("prefix-plan.json"),
                                       Path("lean-toolchain"), Path("lake-manifest.json"), *lakefiles])


def prepare_consumer(project, output):
    project.mkdir(parents=True)
    restore(project, output / "common", "common")
    version = COMMON["run"](project, "lean", "--version", capture=True).strip()
    if COMMON["COMPILER"] not in version:
        raise ValueError(f"unexpected compiler: {version}")
    print(version, flush=True)
    # Hydrate pinned Mathlib objects. The upstream and generated import closure
    # is supplied by the common checkpoint and is not rebuilt in this job.
    COMMON["run"](project, "lake", "exe", "cache", "get")
    locks = json.loads((project / "lake-manifest.json").read_text())
    for package in locks["packages"]:
        checkout = ".lake/packages/" + package["name"]
        revision = COMMON["run"](project, "git", "-C", checkout, "rev-parse", "HEAD", capture=True).strip()
        if revision != package["rev"]:
            raise ValueError(f"unexpected dependency revision for {package['name']}: {revision}")
    return json.loads((project / "prefix-plan.json").read_text())


def associated_objects(project, module):
    # Include every Lean object segment written by the stable compiler.
    siblings = sorted((project / OBJECTS).glob(f"{module}.olean*"))
    if not (project / OBJECTS / f"{module}.olean").is_file():
        raise ValueError(f"missing compiled object for {module}")
    return [path.relative_to(project) for path in siblings]


def build_lane(project, output, lane):
    plan = prepare_consumer(project, output)
    modules = plan[lane]
    for module in modules:
        compile_generated(project, module)
    checkpoint = output / f"lane-{lane}"
    receipts = {name: {str(path): digest(project / path) for path in associated_objects(project, name)}
                for name in modules}
    (project / f"lane-{lane}.json").write_text(json.dumps(receipts, indent=2) + "\n")
    bundle(project, checkpoint, f"lane-{lane}",
           [Path(f"lane-{lane}.json"), *(Path(path) for files in receipts.values() for path in files)])
    print(f"PASS lane={lane} compiled_and_replayed={len(modules)}", flush=True)


def join(project, output):
    plan = prepare_consumer(project, output)
    checked = 0
    for lane, modules in enumerate(plan):
        name = f"lane-{lane}"
        restore(project, output / name, name)
        receipts = json.loads((project / f"{name}.json").read_text())
        if list(receipts) != modules:
            raise ValueError(f"unexpected module listing for {name}")
        for module, digests in receipts.items():
            paths = associated_objects(project, module)
            if digests != {str(path): digest(project / path) for path in paths}:
                raise ValueError(f"unexpected object digests for {module}")
        checked += len(modules)
    if checked != 1186:
        raise ValueError(f"unexpected module total {checked}")
    compile_generated(project, FINAL, {THEOREM}, timeout=900)
    print(f"PASS: original cutoff-eight prefix old sizes 32–250; {checked} lane modules; {THEOREM}", flush=True)
    checkpoint = output / "final"
    bundle(project, checkpoint, "final", [GENERATED / (FINAL + ".lean"), *associated_objects(project, FINAL)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=["common", "lane", "join"])
    parser.add_argument("project", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--retained", type=Path)
    parser.add_argument("--lane", type=int, choices=range(LANE_COUNT))
    args = parser.parse_args()
    project, output = args.project.resolve(), args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    print(f"cgroup_start={json.dumps(cgroup_stats())}", flush=True)
    try:
        if args.phase == "common":
            build_common(project, output / "common", args.retained.resolve() if args.retained else None)
        elif args.phase == "lane":
            if args.lane is None:
                parser.error("--lane is required for the lane phase")
            build_lane(project, output, args.lane)
        else:
            join(project, output)
    finally:
        print(f"cgroup_end={json.dumps(cgroup_stats())}", flush=True)


if __name__ == "__main__":
    main()
