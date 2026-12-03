"""Save the exact reachable Lean source and object pairs for a later import."""
from hashlib import sha256
from io import BytesIO
import gzip
from pathlib import Path
import json
import re
import tarfile

IMPORT = re.compile(r"^(?:(?:public|private|meta)\s+)*import[ \t]+([^\n]+)", re.MULTILINE)
EXTERNAL = {"Mathlib", "Lean", "Std", "Init", "Batteries", "Aesop", "Qq", "ProofWidgets"}


def imports(source):
    return [name for line in IMPORT.findall(source.decode()) for name in line.partition("--")[0].split()]


def pack(project, roots, generated, archive):
    objects = project / ".lake/build/lib/lean"
    pending = set(roots)
    modules = {}
    with tarfile.open(archive, "w:gz", compresslevel=4) as output:
        while pending:
            name = pending.pop()
            if name in modules or name.split(".")[0] in EXTERNAL:
                continue
            if not re.fullmatch(r"\w+(?:\.\w+)*", name):
                raise ValueError(f"Unexpected module {name!r}")
            rel = Path(name.replace(".", "/"))
            sources = [directory / rel.with_suffix(".lean") for directory in [project, *generated]]
            sources = [p for p in sources if p.is_file()]
            if not sources:
                raise FileNotFoundError(f"No proof source for {name}")
            source = sources[0].read_bytes()
            if any(p.read_bytes() != source for p in sources[1:]):
                raise ValueError(f"Conflicting sources for {name}")
            obj = objects / rel.with_suffix(".olean")
            modules[name] = {"source": sha256(source).hexdigest(), "object": sha256(obj.read_bytes()).hexdigest()}
            pending.update(imports(source))
            output.add(sources[0], arcname=str(rel) + ".lean")
            output.add(obj, arcname=str(rel) + ".olean")
        data = json.dumps({"roots": sorted(roots), "modules": modules}, sort_keys=True).encode()
        header = tarfile.TarInfo("manifest.json")
        header.size = len(data)
        output.addfile(header, BytesIO(data))
    print(f"Saved {len(modules)} reachable proof modules for {sorted(roots)}", flush=True)
    return modules


def source_archive(project, generated, modules, path):
    """Write a reproducible source-only copy of the exact reachable proof."""
    with path.open("wb") as raw, gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as stream:
        with tarfile.open(fileobj=stream, mode="w|") as output:
            for name, hashes in sorted(modules.items()):
                rel = Path(name.replace(".", "/") + ".lean")
                source = project / rel
                if not source.is_file():
                    source = generated / rel
                data = source.read_bytes()
                if sha256(data).hexdigest() != hashes["source"]:
                    raise ValueError(f"Source changed while packaging {name}")
                info = tarfile.TarInfo(rel.as_posix())
                info.size = len(data)
                output.addfile(info, BytesIO(data))
    print(f"Source archive {path.name} modules={len(modules)} sha256={sha256(path.read_bytes()).hexdigest()}", flush=True)
