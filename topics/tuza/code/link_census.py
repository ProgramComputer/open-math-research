#!/usr/bin/env python3
"""Exact WKE census. Python standard library; geng supplies isomorph rejection.

No floating point, external matching library, or assertion of proof-assistant coverage.
"""
import argparse
import hashlib
import json
import subprocess
from collections import Counter
from functools import lru_cache
from pathlib import Path


def decode_graph6(line):
    s = line.strip()
    if not s or s.startswith(">>"):
        raise ValueError("expected short graph6 record")
    n = ord(s[0]) - 63
    if not 0 <= n <= 62:
        raise ValueError("only short graph6 supported")
    bits = [((ord(c) - 63) >> shift) & 1 for c in s[1:] for shift in range(5, -1, -1)]
    if len(bits) < n * (n - 1) // 2:
        raise ValueError("short record")
    adj = [0] * n
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            k += 1
    return adj


def matching_oracle(adj):
    @lru_cache(None)
    def best(mask):
        if not mask:
            return ()
        vb = mask & -mask
        v = vb.bit_length() - 1
        rest = mask ^ vb
        result = best(rest)
        nb = adj[v] & rest
        while nb:
            ub = nb & -nb
            nb ^= ub
            candidate = ((v, ub.bit_length() - 1),) + best(rest ^ ub)
            if len(candidate) > len(result):
                result = candidate
        return result
    return best


def wke(adj):
    """Return (Q,M), or None, by exhaustively searching possible Q.

    For fixed Q, all edges of H-Q must be a matching R included in M.
    If so, extend R to a maximum matching off its endpoints. This is
    a complete test, not a greedy matching heuristic.
    """
    n = len(adj)
    full = (1 << n) - 1
    best = matching_oracle(adj)
    nu = len(best(full))
    masks = sorted(range(1 << n), key=lambda q: (q.bit_count(), q))
    for q in masks:
        k = q.bit_count()
        if k > nu:
            break
        residual = full ^ q
        forced = []
        occupied = 0
        for v in range(n):
            if residual >> v & 1:
                nb = adj[v] & residual
                if nb.bit_count() > 1:
                    break
                if nb:
                    u = nb.bit_length() - 1
                    if v < u:
                        forced.append((v, u))
                        occupied |= (1 << v) | (1 << u)
        else:
            m = tuple(forced) + best(full ^ occupied)
            if len(m) >= k:
                return {"Q": [v for v in range(n) if q >> v & 1], "M": m}
    return None


def run(geng, max_order):
    all_rows = []
    exceptional = []
    counts = []
    positive_digest = hashlib.sha256()
    for n in range(1, max_order + 1):
        command = [str(geng), "-cq", "-D3", str(n)]
        p = subprocess.run(command, check=True, text=True, capture_output=True)
        total = 0
        bad = []
        for g6 in p.stdout.splitlines():
            adj = decode_graph6(g6)
            witness = wke(adj)
            total += 1
            row = {"graph6": g6, "order": n, "wke": witness}
            all_rows.append(row)
            if witness is None:
                row = dict(row, edges=[[i, j] for j in range(n) for i in range(j) if adj[i] >> j & 1],
                           degrees=[a.bit_count() for a in adj])
                bad.append(row)
                exceptional.append(row)
            else:
                positive_digest.update((json.dumps(row, sort_keys=True) + "\n").encode())
        counts.append({"order": n, "connected_subcubic": total,
                       "non_wke": len(bad), "non_wke_min_degree": dict(Counter(min(r["degrees"]) for r in bad))})
        print(json.dumps(counts[-1]), flush=True)
    return all_rows, {"predicate": "exists matching M and Q: len(Q)<=len(M), E(H-Q) subset M",
                      "generator": str(geng), "geng_options": "-cq -D3 n",
                      "counts": counts, "non_wke": exceptional,
                      "positive_rows_sha256": positive_digest.hexdigest()}


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--geng", type=Path, required=True)
    p.add_argument("--max-order", type=int, default=11)
    p.add_argument("--output-dir", type=Path, required=True)
    args = p.parse_args()
    rows, summary = run(args.geng, args.max_order)
    args.output_dir.mkdir(parents=True, exist_ok=True)
    (args.output_dir / "link-census.json").write_text(json.dumps(summary, indent=2) + "\n")
    (args.output_dir / "link-witnesses.jsonl").write_text("".join(json.dumps(r, sort_keys=True) + "\n" for r in rows))
