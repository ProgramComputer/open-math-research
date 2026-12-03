"""Check the 80 original signed and located source inventories against the ledger."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import json
import re
import sys

from generate_complete import interval


def regenerate(topic, destination, selected):
    helper = topic / "marked-regular-cutoff"
    sys.path.insert(0, str(helper))
    from generate_physical_windows import GEN, WIDTH, WIDTH_CHOICES, selected_archive
    from generate_physical_join import write
    from check_physical_phases import entrances

    rows = json.loads((helper / "occupancy-physical-results.json").read_text())["slabs"]
    tasks = defaultdict(list)
    slabs = defaultdict(list)
    for n, k, _, _, rank, v, i in entrances(rows):
        tasks[k].append((n, rank, v))
        slabs[k].append(i)
    archive = selected_archive()
    if set(archive) != set(tasks) or set(tasks) != set(range(20, 100)):
        raise ValueError("The certified physical cutoffs differ from the exhaustive cover")
    for k in sorted(selected):
        lo, hi = interval(k)
        if [r[0] for r in tasks[k]] != list(range(lo, hi + 1)):
            raise ValueError(f"Different lower-size list at {k}")
        dest = destination / str(k)
        GEN["write"](dest, k, WIDTH, 24, adaptive=True, gap_block=64, packed_recurrence=True,
                     selected_archive=archive[k], module_prefix="PhysicalLedgerCutoff",
                     width_choices=WIDTH_CHOICES)
        write(dest, k, archive[k], tasks[k], row_ids=slabs[k])


def restore(project, topic, records, fetch, *, complete=True):
    objects = project / ".lake/build/lib/lean"
    seen = set()
    for batch in records:
        group = set(batch["cutoffs"])
        if seen & group or len(group) != len(batch["cutoffs"]):
            raise ValueError("Repeated physical cutoff")
        seen.update(group)
    if not seen <= set(range(20, 100)) or (complete and seen != set(range(20, 100))):
        raise ValueError("Unexpected physical coverage")
    with TemporaryDirectory() as directory:
        root = Path(directory)
        regenerate(topic, root, seen)
        for batch in records:
            expected = {p.stem: p for k in batch["cutoffs"] for p in (root / str(k)).glob("*.lean")}
            restored = set()
            for record in batch["archives"]:
                path = fetch(record)
                with ZipFile(path) as archive:
                    for member in archive.infolist():
                        name = Path(member.filename).name
                        if not re.fullmatch(r"PhysicalLedgerCutoff\d+\w+\.o?lean", name):
                            continue
                        stem = Path(name).stem
                        if stem not in expected or name in restored:
                            raise ValueError(f"Unexpected or repeated module file {name}")
                        data = archive.read(member)
                        if name.endswith(".lean"):
                            if data != expected[stem].read_bytes():
                                raise ValueError(f"Different regenerated source for {stem}")
                            target = project / name
                        else:
                            target = objects / name
                        if target.exists() and target.read_bytes() != data:
                            raise ValueError(f"Conflicting proof input {target}")
                        target.write_bytes(data)
                        restored.add(name)
                print(f"Authenticated archive {record['id']} for {batch['cutoffs']}", flush=True)
            required = {m + ext for m in expected for ext in (".lean", ".olean")}
            if restored != required:
                raise ValueError(f"Missing physical proof files: {sorted(required - restored)}")
            for k in batch["cutoffs"]:
                name = f"PhysicalLedgerCutoff{k}RootLists"
                print(name, sha256(expected[name].read_bytes()).hexdigest(), flush=True)
