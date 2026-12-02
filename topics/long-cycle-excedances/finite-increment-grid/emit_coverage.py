"""Derive coverage of all eligible integer sizes from the checked intervals."""
from itertools import groupby
import json
from pathlib import Path

rows = json.loads(Path(__file__).with_name("endpoints.json").read_text())
print("import GridCoverage\nimport CheckedEndpoints\nnamespace OpenMathResearch.FiniteIncrement")
for rank, blocks in groupby(rows, key=lambda r: r["p"]):
    print(f"private theorem atRank{rank} (n : Nat) (lo : 251 ≤ n) (hi : n ≤ 999)")
    print(f"    (_mesh : {4*rank**2} ≤ n) : Covers n {rank} := by")
    for row in blocks:
        name = f"block_{row['first']}_{rank}"
        final = row["last"] == 999
        if not final:
            print(f"  by_cases until{row['last']} : n ≤ {row['last']}")
        bullet = "  " if final else "  · "
        print(f"{bullet}exact covered_interval {name} {name}_checked (by decide +kernel) (by decide +kernel) rfl")
        print(f"      (by change {row['first']} ≤ n; omega) (by change n ≤ {row['last']}; omega)")
print("theorem checked_block_exists {n p : Nat} (lo : 251 ≤ n) (hi : n ≤ 999)")
print("    (positive : 0 < p) (mesh : 4*p^2 ≤ n) : Covers n p := by")
print("  have small : p ≤ 15 := by")
print("    by_contra! h")
print("    have sq := Nat.pow_le_pow_left (show 16 ≤ p by omega) 2")
print("    omega")
for p in range(1,16):
    print(f"  by_cases eq{p} : p = {p}")
    print(f"  · subst p; exact atRank{p} n lo hi mesh")
print("  omega\n#print axioms checked_block_exists\nend OpenMathResearch.FiniteIncrement")
