#!/usr/bin/env python3
"""Review all 181 finite Laguerre witnesses by reconstructing the ladder graph."""

import argparse
from collections import Counter
import json
from math import gcd
from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent


def enumeration(length):
    """Exhaust all edge subsets and use graph traversal to recover components."""
    edges = [(2 * j, 2 * j + 1) for j in range(length)]
    edges += [(2 * j + row, 2 * j + row + 2)
              for j in range(length - 1) for row in range(2)]
    result = Counter()
    for chosen in range(1 << len(edges)):
        adjacency = [[] for j in range(2 * length)]
        for k, (u, v) in enumerate(edges):
            if (chosen >> k) & 1:
                adjacency[u].append(v)
                adjacency[v].append(u)
        seen = set()
        sizes = []
        for v, neighbors in enumerate(adjacency):
            if not neighbors or v in seen:
                continue
            seen.add(v)
            component = [v]
            for w in component:
                for neighbor in adjacency[w]:
                    if neighbor not in seen:
                        seen.add(neighbor)
                        component.append(neighbor)
            sizes.append(sum(len(adjacency[w]) for w in component) // 2)
        result[max(sizes, default=0), len(sizes)] += 1

    rows = {}
    coefficient = [0] * (length + 1)
    for size in range(len(edges) + 1):
        for pieces in range(length + 1):
            coefficient[pieces] += result[size, pieces]
        if size:
            rows[size, length] = tuple(coefficient)
    return rows


def reconstruct(executable, tasks):
    request = "".join(f"{cap} {length}\n" for cap, length in tasks)
    result = subprocess.run([str(executable)], input=request, check=True,
                            text=True, stdout=subprocess.PIPE)
    polys = {}
    for line in result.stdout.splitlines():
        cap, length, *coef = line.split()
        task = int(cap), int(length)
        assert task not in polys, (task, "duplicate")
        polys[task] = tuple(int(c, 16) for c in coef)
    assert polys.keys() == set(tasks), ("missing or unexpected task", polys.keys() ^ set(tasks))
    return polys


def laguerre(coef, a, b):
    """Return b^(2d-2) times the Laguerre expression at a/b, d = degree."""
    d = len(coef) - 1
    powers_a = [a ** j for j in range(d + 1)]
    powers_b = [b ** (d - j) for j in range(d + 1)]
    f = sum(c * powers_a[j] * powers_b[j] for j, c in enumerate(coef))
    df = sum(j * coef[j] * powers_a[j - 1] * powers_b[j] for j in range(1, d + 1))
    ddf = sum(j * (j - 1) * coef[j] * powers_a[j - 2] * powers_b[j]
              for j in range(2, d + 1))
    return df * df - f * ddf


def perfect_matchings(length):
    previous = current = 1
    for j in range(1, length):
        previous, current = current, previous + current
    return current


def verify(executable, path, controls):
    data = json.loads(path.read_text())
    assert sorted(row["cap"] for row in data) == list(range(85, 266))
    tasks = [(row["cap"], row["length"]) for row in data]
    direct = {}
    for length in range(1, controls + 1):
        direct.update(enumeration(length))
    polys = reconstruct(executable, tasks + list(direct))
    for task, coefficients in direct.items():
        assert polys[task] == coefficients, (task, "direct graph enumeration mismatch")
    print(f"Reproduced {len(direct)} controls by direct edge-subset enumeration.")

    total = 0
    for row in data:
        cap, length = row["cap"], row["length"]
        a, b = row["a"], row["b"]
        assert b > 0 and a < 0 and gcd(a, b) == 1, (cap, "invalid rational")
        coefficients = polys[cap, length]
        expected = tuple(int(c) for c in row["coefficients"])
        assert len(coefficients) == len(expected) == length + 1, (cap, "wrong degree")
        for j, (found, target) in enumerate(zip(coefficients, expected)):
            assert found == target, (cap, length, j, found, target)
        assert coefficients[0] == 1, (cap, "empty packing")
        assert coefficients[-1] == perfect_matchings(length), (cap, "perfect matchings")
        assert sum(coefficients) <= 1 << (3 * length - 2), (cap, "too many edge subsets")
        value = laguerre(coefficients, a, b)
        assert value == int(row["laguerre"]), (cap, "Laguerre mismatch", value, row["laguerre"])
        assert value < 0, (cap, "not a Laguerre violation")
        total += len(coefficients)
    print(f"Reproduced {total} coefficients and {len(data)} negative Laguerre values "
          f"for caps {min(row['cap'] for row in data)}–{max(row['cap'] for row in data)}.")


def main():
    if not __debug__:
        raise RuntimeError("execute without Python -O so certificate checks stay enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--compiler", default="c++")
    parser.add_argument("--executable", type=Path)
    parser.add_argument("--controls", type=int, choices=range(0, 7), default=6)
    args = parser.parse_args()
    if args.executable:
        verify(args.executable.resolve(), args.certificate, args.controls)
    else:
        with tempfile.TemporaryDirectory(prefix="verify-ladder-") as scratch:
            executable = Path(scratch) / "frontier"
            subprocess.run([args.compiler, "-std=c++20", "-O3", "-Wall", "-Wextra",
                            "-pedantic", str(HERE / "frontier.cpp"), "-o", str(executable)],
                           check=True)
            verify(executable, args.certificate, args.controls)


if __name__ == "__main__":
    main()
