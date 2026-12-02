"""Independently compare both generated gap tables and check their Arb placements."""

import argparse
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

from flint import arb, ctx

ROOT = Path(__file__).resolve().parents[4]
REVISION = "97b252e4e9a8c53cda29bff6c95fb0bcbd8d8c37"
SHARDS = "topics/long-cycle-excedances/intermediate/witness-ledger/shards"
ARCHIVE_DIGEST = "8f8115d4f203840560dd74f7cf12654d0bca00561c8ff473f27ed6af3f20a73e"
CUTOFF_DIGEST = "7c6ce6fe7a7612ffc71e299c7a2ef2049fe71e1db09f0b360383b3c2ff24f739"
RECORD = re.compile(r"⟨(\d+),\s*(13),\s*(\d+),\s*⟨(\d+),\s*(\d+)⟩,\s*⟨(\d+),\s*(\d+)⟩⟩")


def pinned_blob(name):
    return subprocess.check_output(["git", "show", f"{REVISION}:{SHARDS}/{name}"], cwd=ROOT)


def archive_records():
    manifest = json.loads(pinned_blob("manifest.json"))
    full_digest, cutoff_digest = sha256(), sha256()
    records = []
    for shard in manifest["shards"]:
        compressed = pinned_blob(shard["file"])
        if sha256(compressed).hexdigest() != shard["gzip_sha256"]:
            raise ValueError(f"Shard digest mismatch for {shard['file']}")
        raw = gzip.decompress(compressed)
        full_digest.update(raw)
        for line in raw.splitlines(keepends=True):
            gap = tuple(map(int, line.split(b",")))
            if gap[1] == 13:
                records.append(gap)
                cutoff_digest.update(line)
    if (full_digest.hexdigest(), cutoff_digest.hexdigest()) != (ARCHIVE_DIGEST, CUTOFF_DIGEST):
        raise ValueError("Archive or cutoff digest mismatch")
    return records


def source_records(path):
    return [tuple(map(int, numbers)) for numbers in RECORD.findall(path.read_text())]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("generated", type=Path)
    generated = parser.parse_args().generated
    archived = archive_records()
    signs = [gap for path in sorted(generated.glob("LedgerCutoff13Gaps*.lean"))
             for gap in source_records(path)]
    geometry = source_records(generated / "Cutoff13Geometry.lean")
    if signs != archived or geometry != archived:
        raise ValueError("The archived, sign and placement records differ")
    if len(archived) != 239 or sorted({gap[0] for gap in archived}) != list(range(251, 260)):
        raise ValueError("Unexpected cutoff-13 scope")

    ctx.prec = 300
    pi = arb.pi()
    phase = {}
    for n, k, j, a, ae, b, be in archived:
        left_angle, right_angle = Fraction(j, n), Fraction(j + 1, n)
        for index in (left_angle, right_angle):
            if index not in phase:
                theta = pi * index.numerator / index.denominator
                phase[index] = (-pi * theta.cos() / theta.sin()).exp()
        left, right = arb(a) / 2**ae, arb(b) / 2**be
        if not phase[left_angle] < left < right < phase[right_angle]:
            raise ValueError(f"Strict placement failed at {(n, k, j)}")
    print(f"PASS: {len(archived)} identical gap records, {len(phase)} phase boundaries and "
          f"{3 * len(archived)} strict Arb interval comparisons")


if __name__ == "__main__":
    main()
