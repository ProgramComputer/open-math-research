"""Exact counterexamples for proposed extensions. Run with assertions enabled."""

from pathlib import Path
import json
from components import rows, laguerre_numerator, homogenized


def derivative(p):
    return [j * c for j, c in enumerate(p) if j]


def verify():
    data = json.loads(Path(__file__).with_name("witnesses.json").read_text())
    assert [v["cap"] for v in data["laguerre"]] == list(range(6, 85))
    for v in data["laguerre"]:
        s, n, a, b = v["cap"], v["length"], v["a"], v["b"]
        assert b > 0
        p = dict(rows(s, n))[n]
        assert p == v["coefficients"] and len(p) == n + 1
        assert laguerre_numerator(p, a, b) == v["numerator"] < 0
    six = dict(rows(6, 89))
    p, q = six[84], six[85]
    w = data["wronskian"]
    assert p == w["p"] and q == w["q"]

    def W(a, b):
        return homogenized(derivative(q), a, b) * homogenized(p, a, b) - homogenized(
            derivative(p), a, b
        ) * homogenized(q, a, b)

    assert W(-659, 100) == w["numerator"] < 0 < W(0, 1) == 322
    diagonal = dict(rows(8, 8))[8]
    assert diagonal == data["diagonal"]
    assert laguerre_numerator(diagonal, -4, 1) == -434928510089
    print(
        "Negative Laguerre values for caps 6 through 84. Cap six also fails strict alternation at 84/85. Diagonal failure at 8."
    )


if __name__ == "__main__":
    verify()
