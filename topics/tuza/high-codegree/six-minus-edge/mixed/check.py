"""Rebuild and verify the nine mixed spike-graph certificates."""

import argparse
from collections import Counter
from functools import cache
import gzip
from itertools import combinations, permutations, product
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
C = tuple(range(4))
PAIRS = tuple(combinations(C, 2))
EDGES = tuple(e for e in combinations(range(6), 2) if e != (4, 5))
MASKS = (1, 3, 7, 11, 12, 13, 15, 30, 31)


def require(test, message):
    if not test:
        raise ValueError(message)


def pair(a, b):
    return tuple(sorted((a, b)))


def permuted(mask, perm):
    return sum(
        1 << PAIRS.index(pair(perm[a], perm[b]))
        for k, (a, b) in enumerate(PAIRS)
        if mask >> k & 1
    )


def relabel(t, perm):
    return tuple(t[i] for i in perm)


@cache
def state(s, occupied, blocked, prepaid):
    require(
        not occupied & ~blocked and max(occupied, blocked, prepaid) < (4 << s),
        "invalid wing state",
    )

    def rename(mask, p):
        return (mask & 3) | sum(4 << k for j, k in enumerate(p) if mask & (4 << j))

    return min(
        (rename(occupied, p) * 32 + rename(blocked, p)) * 32 + rename(prepaid, p)
        for p in permutations(range(s))
    )


@cache
def core_packings():
    unions = {frozenset()}
    for t in combinations(range(6), 3):
        edges = frozenset(combinations(t, 2))
        if edges <= set(EDGES):
            unions |= {u | edges for u in unions if not u & edges}
    return unions


def core_rule(witness, mask, states, deg, autos):
    require(len(witness) == 16, "malformed core witness")
    d, *indices = witness[:5]
    x, p, spikes = witness[5:8]
    selected = witness[8:12]
    order = tuple(witness[12:])
    require(order in autos, "template ordering does not preserve this spike graph")
    require(
        0 <= x < 2**14 and 0 <= p < 2**14 and spikes >= 0 and not spikes & ~mask,
        "bad masks",
    )
    bought = {e for j, e in enumerate(EDGES) if x >> j & 1}
    packed = frozenset(e for j, e in enumerate(EDGES) if p >> j & 1)
    require(packed in core_packings(), "invalid core packing")
    size = len(packed) // 3
    spikes_at = [[] for _ in C]
    skeleton = set(EDGES)
    for j, (a, b) in enumerate(PAIRS):
        if not mask >> j & 1:
            continue
        for c in (a, b):
            e = pair(c, 6 + j)
            if selected[c] >> len(spikes_at[c]) & 1:
                bought.add(e)
            spikes_at[c].append(e)
            skeleton.add(e)
        if spikes >> j & 1:
            t = frozenset(combinations((a, b, 6 + j), 2))
            require(not packed & t, "spike packing collision")
            packed |= t
            size += 1
    require(
        all(0 <= f < (1 << n) for f, n in zip(selected, deg)),
        "nonexistent purchased spoke",
    )
    require(
        (packed or bought) and len(bought) - 2 * size == d,
        "empty template or incorrect cost",
    )
    missed = set()
    for tri in combinations(range(12), 3):
        t = set(combinations(tri, 2))
        if t <= skeleton and not bought & t:
            missed |= t
    require(not missed & packed, "packed edge on an uncovered central triangle")
    local = []
    for c in C:
        edges = [pair(c, 4), pair(c, 5), *spikes_at[c]]

        def encode(es):
            return sum(1 << j for j, e in enumerate(edges) if e in es)

        local.append(
            state(deg[c], encode(packed), encode(packed | missed), encode(bought))
        )
    require(
        relabel(local, order) == tuple(states[n][k] for n, k in zip(deg, indices)),
        "wrong boundary state",
    )
    return (d, *indices)


def regenerate(cxx, states, ceilings, identities):
    with TemporaryDirectory() as temp:
        tmp = Path(temp)
        for name in ("domain", "prices"):
            subprocess.run(
                [cxx, "-O3", "-std=c++20", HERE / (name + ".cpp"), "-o", tmp / name],
                check=True,
            )
        for s in range(4):
            infile = tmp / "states.tsv"
            infile.write_text("".join(f"{k} {q}\n" for k, q in states[s].items()))
            capfile = tmp / "ceilings.tsv"
            columns = len(states[s])
            require(
                all(len(v) == columns for v in ceilings[s])
                and len(identities[s]) == len(ceilings[s]),
                "invalid ceiling matrix",
            )
            capfile.write_text(
                "".join(" ".join(map(str, v)) + "\n" for v in ceilings[s])
            )
            with subprocess.Popen(
                [tmp / "domain", str(s)], stdout=subprocess.PIPE
            ) as stream:
                p = subprocess.run(
                    [tmp / "prices", infile, str(s), capfile],
                    stdin=stream.stdout,
                    check=True,
                    stdout=subprocess.PIPE,
                    text=True,
                )
                stream.stdout.close()
                require(stream.wait() == 0, "domain generation failed")
            rows = [tuple(map(int, l.split())) for l in p.stdout.splitlines()]
            raw, classes, dominated, individual, direct_sites = rows[0]
            require(
                raw == (33059, 28816, 39377, 54596)[s]
                and dominated + individual == 2 * raw
                and individual == (0, 56, 0, 0)[s]
                and direct_sites == (0, 28, 0, 0)[s],
                "incomplete orientation count",
            )
            keys = set(rows[1:])
            require(
                classes == len(rows) - 1 == len(keys)
                and set(map(tuple, identities[s])) <= keys,
                "invalid class provenance",
            )
            print(
                f"{s} spikes: {raw} raw wings, {classes} classes, {len(ceilings[s])} ceiling vectors, {len(states[s])} used states; "
                f"{dominated} dominated orientations, {individual} orientations covered at {direct_sites} individual sites",
                flush=True,
            )


def replay(mask, case, states, maxima):
    deg = tuple(sum(mask >> j & 1 for j, t in enumerate(PAIRS) if c in t) for c in C)
    autos = tuple(p for p in permutations(C) if permuted(mask, p) == mask)
    bank = [core_rule(row, mask, states, deg, autos) for row in case["templates"]]
    groups = []
    reverse = {}
    for j, (s, *members) in enumerate(case["groups"]):
        h = frozenset(members)
        require(
            s in deg
            and h
            and len(h) == len(members)
            and min(h) >= 0
            and max(h) < len(maxima[s]),
            "invalid group",
        )
        k = (s, h)
        require(k not in reverse, "duplicate group")
        groups.append(k)
        reverse[k] = j
    root = tuple(reverse[(s, frozenset(range(len(maxima[s]))))] for s in deg)

    def normalize(t):
        return min(relabel(t, p) for p in autos)

    steps = {}
    for row in case["nodes"]:
        t = tuple(row[:4])
        require(
            t == normalize(t)
            and t not in steps
            and all(0 <= i < len(groups) and groups[i][0] == s for i, s in zip(t, deg)),
            "invalid decision node",
        )
        steps[t] = tuple(row[4:])
    index = [{k: i for i, k in enumerate(ss)} for ss in states]

    @cache
    def levels(j, col):
        n, g = groups[j]
        slices = {}
        for i in g:
            slices.setdefault(maxima[n][i][index[n][col]], set()).add(i)
        return {v: frozenset(h) for v, h in slices.items()}

    seen = set()
    witnesses = set()

    @cache
    def visit(t):
        require(t in steps, ("missing decision", mask, t))
        seen.add(t)
        tag, *r = steps[t]
        if tag == "H":
            require(len(r) == 3, "invalid binary node")
            a, u, v = r
            require(
                0 <= a < 4 and 0 <= u < len(groups) and 0 <= v < len(groups),
                "invalid split indices",
            )
            n, g = groups[t[a]]
            n1, U = groups[u]
            n2, V = groups[v]
            require(
                n == n1 == n2 and not U & V and U | V == g, "invalid binary partition"
            )
            for j in (u, v):
                child = list(t)
                child[a] = j
                visit(normalize(child))
            return
        require(
            tag in ("L", "S") and len(r) == 1 and 0 <= r[0] < len(bank),
            "unknown cost rule",
        )
        witnesses.add(r[0])
        d, *cs = bank[r[0]]
        parts = [levels(j, k) for j, k in zip(t, cs)]
        if tag == "L":
            require(d + sum(max(p) for p in parts) <= 0, ("uncovered leaf", mask, t, r))
            return
        for vals in product(*parts):
            if d + sum(vals) > 0:
                child = tuple(reverse[(s, h[v])] for s, h, v in zip(deg, parts, vals))
                require(
                    any(
                        len(groups[a][1]) < len(groups[b][1]) for a, b in zip(child, t)
                    ),
                    "nonshrinking cost split",
                )
                visit(normalize(child))

    visit(normalize(root))
    require(
        seen == set(steps) and len(witnesses) == len(bank), "unused nodes or witnesses"
    )
    counts = Counter(steps[t][0] for t in seen)
    print(
        f"mask {mask}: {len(seen)} nodes, {counts['S']} cost splits, {counts['H']} binary splits, {counts['L']} terminal bounds, {len(bank)} core witnesses"
    )
    return len(seen)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cxx", default="c++")
    args = p.parse_args()
    with gzip.open(HERE / "certificates.json.gz", "rt") as f:
        data = json.load(f)
    cases = {int(k): v for k, v in data["cases"].items()}
    require(tuple(sorted(cases)) == MASKS, "wrong mixed topologies")
    require(
        {min(permuted(m, p) for p in permutations(C)) for m in range(1, 63)}
        == set(MASKS),
        "incomplete mixed shape list",
    )
    states = [dict(v) for v in data["states"]]
    for s, ss in enumerate(states):
        require(
            len(ss) == len(data["states"][s]) and tuple(ss) == tuple(sorted(ss)),
            "invalid state labels",
        )
        for k, q in ss.items():
            require(q == state(s, q >> 10, (q >> 5) & 31, q & 31), "noncanonical state")
    maxima = data["ceilings"]
    regenerate(args.cxx, states, maxima, data["classes"])
    n = sum(replay(m, cases[m], states, maxima) for m in MASKS)
    require(n == 838, "unexpected mixed node count")
    print("All nine mixed spike graphs covered; no residual products.")


if __name__ == "__main__":
    main()
