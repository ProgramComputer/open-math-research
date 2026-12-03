"""Partition the original physical certificates without splitting an archive."""
import json
from pathlib import Path

CONFIG = Path(__file__).with_name("physical-inventory.json")


def partitions(config):
    groups = [[] for _ in range(4)]
    seen = set()
    for record in sorted(config["physical"], key=lambda r: (-len(r["cutoffs"]), r["cutoffs"])):
        cuts = record["cutoffs"]
        if not cuts or seen.intersection(cuts) or len(set(cuts)) != len(cuts):
            raise ValueError("Empty or duplicated physical cutoff group")
        seen.update(cuts)
        min(groups, key=lambda g: sum(len(b["cutoffs"]) for b in g)).append(record)
    if seen != set(range(20, 100)):
        raise ValueError("Require every physical cutoff exactly once")
    return groups


def roots(records):
    return {f"PhysicalLedgerCutoff{k}RootLists" for rec in records for k in rec["cutoffs"]}


def grouped_roots():
    return {f"physical-{i}": roots(records)
            for i, records in enumerate(partitions(json.loads(CONFIG.read_text())))}
