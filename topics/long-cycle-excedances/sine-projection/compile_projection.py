"""Compile the generated partition, retaining diagnostics if a single leaf stalls."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from threading import Event
import shutil
import subprocess
import sys


def compile_generated(project, common, jobs, *, generated_root, generators, imports_of):
    generated = project / "generated-amplitude"
    generated.mkdir()
    for script, extra in generators:
        subprocess.run([sys.executable, "-B", str(script), str(generated), *extra], check=True)
    sources = {p.stem: p for p in sorted(generated.glob("*.lean"))}
    if generated_root not in sources:
        raise ValueError(f"Generator did not produce {generated_root}")
    imports = {
        name: set(imports_of(path.read_bytes())) & sources.keys()
        for name, path in sources.items()
    }
    objects = project / ".lake/build/lib/lean"

    failed = Event()

    def compile_one(name):
        if failed.is_set():
            raise RuntimeError("A preceding generated module failed")
        source = sources[name]
        print(f"Start {name}", flush=True)
        timer = shutil.which("timeout") or shutil.which("gtimeout")
        limit = [timer, "900"] if timer and "FourierBatch" in name else []
        result = subprocess.run(
            [*limit, "lake", "env", "lean", "-DwarningAsError=true", f"--root={generated}",
             "-o", str(objects / (name + ".olean")), str(source)],
            cwd=project, capture_output=True, text=True,
        )
        if result.returncode:
            failed.set()
            print(f"Failure {name} {result.returncode}", result.stdout, result.stderr, flush=True)
        return name, result

    with ThreadPoolExecutor(jobs) as workers:
        while imports:
            ready = [name for name, deps in imports.items() if not deps]
            if not ready:
                raise ValueError("Cyclic generated ledger imports")
            for name, result in workers.map(compile_one, ready):
                digest = sha256(sources[name].read_bytes()).hexdigest()
                print(f"Compile generated {name} source-sha256={digest}", flush=True)
                print(result.stdout, end="", flush=True)
                print(result.stderr, end="", flush=True)
                result.check_returncode()
                del imports[name]
            for deps in imports.values():
                deps.difference_update(ready)
    common["run"](project, "lake", "env", "leanchecker", "--verbose", generated_root)
    print(f"kernel_replay_exit=0 {generated_root} ({len(sources)} generated modules)", flush=True)
