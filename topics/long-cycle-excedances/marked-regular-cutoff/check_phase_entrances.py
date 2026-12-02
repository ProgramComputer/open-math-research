"""Compare the arithmetic entrance of each occupation slab with the archived phase ranks."""

import gzip
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
LEDGER_COMMIT = "2f8aca2851ed5b4e7a93ef0ebf212840c7367873"
LEDGER_DIR = "topics/long-cycle-excedances/intermediate/witness-ledger/shards"


def ledger_file(name):
    return subprocess.check_output(["git", "show", f"{LEDGER_COMMIT}:{LEDGER_DIR}/{name}"], cwd=HERE)


def first_rank(n):
    return isqrt(49*n)//20 + 1


def archived_ends():
    manifest = json.loads(ledger_file("manifest.json"))
    whole = sha256()
    ends = {}
    for shard in manifest["shards"]:
        packed = ledger_file(shard["file"])
        if sha256(packed).hexdigest() != shard["gzip_sha256"]:
            raise ValueError(f"Shard hash mismatch for {shard['file']}")
        raw = gzip.decompress(packed)
        whole.update(raw)
        for line in raw.splitlines():
            n, k, rank = map(int, line.split(b",", 3)[:3])
            if 251 <= n < 1000 and 4*k <= n < 20*k:
                if rank != ends.get((n, k), first_rank(n)):
                    raise ValueError(f"Gap or duplicate at {(n, k, rank)}")
                ends[n, k] = rank+1
    if whole.hexdigest() != manifest["stream_sha256"]:
        raise ValueError("Uncompressed ledger hash mismatch")
    return ends, whole.hexdigest()


def entrance_ok(n, k, rank, floor):
    p = 3141592*rank
    d = 1000000*n
    return 5040*floor*d**7 + 840*k*p**3*d**4 + k*p**7 <= 5040*k*p*d**6 + 42*k*p**5*d**2


def audit():
    archived, stream_hash = archived_ends()
    pairs = immediate = lower_ranks = archived_ranks = 0
    max_entrance = 0
    digest = sha256()
    for n in range(251, 1000):
        for k in range(n//20+1, n//4+1):
            first = first_rank(n)
            floor = 7 if n < 7*k else 5
            entrance = first
            while entrance <= n//2 and not entrance_ok(n, k, entrance, floor):
                entrance += 1
            end = archived.get((n, k), first)
            if entrance > n//2 or end < entrance:
                raise ValueError(f"Uncovered entrance at {(n, k, entrance, end)}")
            pairs += 1
            immediate += first == entrance
            lower_ranks += entrance-first
            archived_ranks += end-first
            max_entrance = max(max_entrance, entrance)
            digest.update(f"{n},{k},{first},{entrance},{end},{floor}\n".encode("ascii"))
    return dict(ledger_commit=LEDGER_COMMIT, ledger_sha256=stream_hash,
                pairs=pairs, entrance_at_first_rank=immediate, lower_ranks=lower_ranks,
                available_archived_ranks=archived_ranks, largest_entrance=max_entrance,
                pair_entrances_sha256=digest.hexdigest())


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
