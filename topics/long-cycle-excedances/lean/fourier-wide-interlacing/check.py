"""Build and replay the unconditional wide-aspect interlacing theorem."""
import argparse
from hashlib import sha256
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
BASE = runpy.run_path(str(LEAN / "angular-interlacing/check.py"))
ROOT = "RepositoryWideInterlacing"
CHECKED = {ROOT, "RepositoryWideRootTransfer", "RepositoryWidePhaseTransfer",
           "FourierPhaseEntrance", "RepositoryAllWideCenteredRows"}
FINAL = "RepositoryQuotientAudit.original_wide_aspect_interlacing"


def apply_fourier_ports(ordered):
    ports = {
        patch.stem: patch
        for folder in ("fourier-amplitude", "fourier-numerator")
        for patch in sorted((LEAN / folder / "ports").glob("*.patch"))
    }
    imports = BASE["imports"]
    with TemporaryDirectory() as directory:
        for module, (source, data) in ordered.items():
            if module not in ports:
                continue
            patch = ports[module].read_bytes()
            target = Path(directory) / source.name
            target.write_bytes(data)
            subprocess.run(["patch", "--batch", "--forward", "--silent", "--fuzz=0", str(target)],
                           input=patch, check=True)
            compiled = target.read_bytes()
            old_local = [name for name in imports(data) if name.split(".")[0] not in BASE["EXTERNAL"]]
            new_local = [name for name in imports(compiled) if name.split(".")[0] not in BASE["EXTERNAL"]]
            if old_local != new_local:
                raise ValueError(f"Fourier port changes the planned local imports of {module}")
            print(f"Port {module} source-sha256={sha256(data).hexdigest()} "
                  f"patch-sha256={sha256(patch).hexdigest()} "
                  f"input-sha256={sha256(compiled).hexdigest()}", flush=True)
            ordered[module] = source, compiled


def main(root=ROOT, checked=CHECKED, final=FINAL, extra_dirs=(), restore_upstream=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", nargs="?", type=Path)
    parser.add_argument("--retained-imports", type=Path)
    parser.add_argument("--plan", action="store_true")
    if restore_upstream is not None:
        parser.add_argument("--verified-upstream", type=Path, help="authenticated prerequisite proof objects")
    args = parser.parse_args()
    directories = (*extra_dirs, *BASE["SOURCE_DIRS"], *(path for path in sorted(LEAN.glob("fourier-*"))
                                          if path.is_dir()))
    ordered, frozen = BASE["plan"](root, checked, directories)
    apply_fourier_ports(ordered)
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
    reuse = restore_upstream is not None and args.verified_upstream is not None
    if reuse:
        restore_upstream(project, args.verified_upstream.resolve(strict=True))
    BASE["compile_closure"](project, ordered, frozen, new=checked, final=final, strict=True, reuse=reuse)


if __name__ == "__main__":
    main()
