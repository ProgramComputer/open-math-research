"""Emit a kernel-checkable Lean proof for every binomial grid and budget in endpoints.json."""
import json
from pathlib import Path


def emit(records):
    print("import EndpointArithmetic")
    print("set_option maxRecDepth 100000")
    print("set_option maxHeartbeats 10000000")
    print("namespace OpenMathResearch.FiniteIncrement")
    names = []
    for row in records:
        name = f"block_{row['first']}_{row['p']}"
        names.append(name)
        n, last, p, h = (row[k] for k in ('first', 'last', 'p', 'h'))
        denominator = p**n
        billionths = (10**9 * int(row['peak']) + denominator - 1) // denominator
        values = (n, last, p, h, f"{billionths} * {p}^{n} / 1000000000")
        print(f"def {name} : Block := ⟨{', '.join(map(str, values))}⟩")
        print(f"theorem {name}_checked : checksBlock {name} = true := by decide +kernel")
    print("def checkedEndpoints : List {b : Block // checksBlock b = true} := [")
    print(",\n".join(f"  ⟨{n}, {n}_checked⟩" for n in names) + "]")
    print("theorem checkedEndpointCount : checkedEndpoints.length = 84 := rfl")
    print("#print axioms checkedEndpoints")
    print("end OpenMathResearch.FiniteIncrement")


if __name__ == '__main__':
    emit(json.loads(Path(__file__).with_name("endpoints.json").read_text()))
