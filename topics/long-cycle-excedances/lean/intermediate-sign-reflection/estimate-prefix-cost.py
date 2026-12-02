"""Plan adaptive prefixes for all 540,468 gaps in the sub-1,000 ledger."""

from collections import Counter, defaultdict
import gzip
from hashlib import sha256
import json
from pathlib import Path
import runpy

GEN = runpy.run_path(str(Path(__file__).with_name("generate.py")))


def read_target_ledger():
    archive = GEN["ARCHIVE"]
    manifest = json.loads((archive / "manifest.json").read_bytes())
    cutoffs = defaultdict(lambda: defaultdict(list))
    stream = sha256()
    for shard in manifest["shards"]:
        raw = (archive / shard["file"]).read_bytes()
        if sha256(raw).hexdigest() != shard["gzip_sha256"]:
            raise ValueError(f"Unexpected compressed input {shard['file']}")
        data = gzip.decompress(raw)
        stream.update(data)
        for record in data.splitlines():
            n, k, *gap = map(int, record.split(b","))
            if 251 <= n < 1000 and 8 <= k and 4*k <= n < 20*k:
                cutoffs[k][n].append(gap)
    count = sum(len(gaps) for sizes in cutoffs.values() for gaps in sizes.values())
    if stream.hexdigest() != GEN["STREAM_SHA"] or count != 540468:
        raise ValueError("Unexpected ledger identity or extent")
    return cutoffs


def main():
    histogram = Counter()
    rows_fixed = rows_adaptive = fixed_modules = grouped_modules = 0
    for k, archive in sorted(read_target_ledger().items()):
        last = max(archive) + 1
        weights, rows = GEN["rounded_rows"](k, 60, last)
        schedule = GEN["prefix_schedule"](archive, rows, 60)
        cutoff_width = max(schedule.values())
        histogram.update(schedule.values())
        rows_fixed += (last-k) * sum(min(i, len(weights)) for i in range(1, 60))
        rows_adaptive += (last-k) * sum(min(i, len(weights)) for i in range(1, cutoff_width))
        fixed_modules += len(archive)
        grouped_modules += sum(1 for _ in GEN["endpoint_groups"](archive, 64))
        print(f"Cutoff {k}: {len(schedule)} gaps, maximum prefix {cutoff_width}", flush=True)
    count = sum(histogram.values())
    print(json.dumps({
        "gaps": count,
        "width_counts": dict(sorted(histogram.items())),
        "mean_gap_width": sum(width * multiplicity for width, multiplicity in histogram.items()) / count,
        "fixed_recurrence_products": rows_fixed,
        "adaptive_recurrence_products": rows_adaptive,
        "fixed_sign_modules": fixed_modules,
        "grouped_sign_modules": grouped_modules,
    }, indent=2))


if __name__ == "__main__":
    main()
