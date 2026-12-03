"""Merge pinned proof archives, requiring one source for each Lean module."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tarfile
import time
from zipfile import ZipFile

from pack_modules import imports, EXTERNAL


def fetch(directory, record):
    artifact = int(record["id"])
    path = directory / f"{artifact}.zip"
    if not path.exists():
        temp = path.with_suffix(".part")
        for delay in (0, 4, 12, 30, 60):
            time.sleep(delay)
            with temp.open("wb") as stream:
                result = subprocess.run(["gh", "api",
                    f"repos/ProgramComputer/open-math-research/actions/artifacts/{artifact}/zip"],
                    stdout=stream)
            if result.returncode == 0:
                break
        result.check_returncode()
        temp.replace(path)
    h = sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    if h.hexdigest() != record["sha256"]:
        raise ValueError(f"Incorrect archive digest for {artifact}")
    return path


def restore_bundle(project, path, member, required_roots):
    """Authenticate all members before invoking Lean with the resulting search path."""
    objects = project / ".lake/build/lib/lean"
    seen = {}
    manifest = None
    dependencies = {}
    with ZipFile(path) as archive:
        hits = [i for i in archive.infolist() if Path(i.filename).name == member]
        if len(hits) != 1:
            raise ValueError(f"Missing or repeated {member}")
        with archive.open(hits[0]) as stream, tarfile.open(fileobj=stream, mode="r|gz") as tar:
            for entry in tar:
                if not entry.isfile():
                    raise ValueError(f"Nonregular archive input {entry.name}")
                data = tar.extractfile(entry).read()
                if entry.name == "manifest.json":
                    if manifest is not None:
                        raise ValueError("Repeated manifest")
                    manifest = json.loads(data)
                    continue
                match = re.fullmatch(r"(\w+(?:/\w+)*)\.(o?lean)", entry.name)
                if not match:
                    raise ValueError(f"Invalid archive member {entry.name}")
                name = match[1].replace("/", ".")
                source = match[2] == "lean"
                role = "source" if source else "object"
                pair = seen.setdefault(name, {})
                if role in pair:
                    raise ValueError(f"Duplicate {entry.name}")
                pair[role] = sha256(data).hexdigest()
                target = (project if source else objects) / entry.name
                if source:
                    dependencies[name] = imports(data)
                if target.exists():
                    if source and target.read_bytes() != data:
                        raise ValueError(f"Two different Lean sources for {name}")
                    # A repeated object may carry a different build path. Keep
                    # the first verified copy and require identical sources.
                    continue
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
    if not manifest or manifest["modules"] != seen:
        raise ValueError(f"Invalid inventory for {member}")
    if set(manifest["roots"]) != set(required_roots):
        raise ValueError(f"Unexpected roots for {member}")
    pending = set(required_roots)
    visited = set()
    while pending:
        name = pending.pop()
        if name in visited or name.split(".")[0] in EXTERNAL:
            continue
        if name not in seen or set(seen[name]) != {"source", "object"}:
            raise ValueError(f"Unpaired dependency {name} in {member}")
        visited.add(name)
        pending.update(dependencies[name])
    if visited != set(seen):
        raise ValueError(f"Unreachable inputs in {member}")
    print(f"Authenticated {len(visited)} source and object pairs from {member}", flush=True)
