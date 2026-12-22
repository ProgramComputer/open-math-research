"""Compare every finite witness in Table 1 with the independent sign audit."""

from fractions import Fraction
import json
from pathlib import Path
import re


def witnesses_in_table(source):
    table = source.split(r"\label{witness}", 1)[1].split(r"\end{table}", 1)[0]
    letters = {
        key: Fraction(arg)
        for key, arg in re.findall(r"([a-z]) & \$(-[\d/]+)\$", table)
    }
    found = {}
    for start, entries in re.findall(r"^(\d+) & ([\da-z& ]+)\\\\", table, re.M):
        cells = entries.split(" & ")
        assert len(cells) == 10
        for offset, cell in enumerate(cells):
            index = int(start) + offset
            assert index not in found
            found[index] = (int(cell[:-1]), letters[cell[-1]])
    return found


def expected_witnesses(topic):
    # The three direct frontier checks in review/classification-audit.py.
    expected = {6: (89, Fraction(-33, 5)), 7: (8, -4), 8: (8, -4)}
    for path in (topic / "finite-lean/small-marked.json", topic / "finite.json"):
        for row in json.loads(path.read_text()):
            cap = row["cap"]
            assert 3 * row["length"] - 2 < 2 * (cap + 1)
            assert cap not in expected
            expected[cap] = row["length"], Fraction(row["a"], row["b"])
    assert sorted(expected) == list(range(6, 266))
    return expected


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions to run this check.")
    topic = Path(__file__).resolve().parents[1]
    printed = witnesses_in_table((topic / "paper.tex").read_text())
    expected = expected_witnesses(topic)
    assert printed == expected, set(printed.items()) ^ set(expected.items())
    print("All 260 finite witnesses in Table 1 match the sign audit.")
