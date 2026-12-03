"""Reproduce the split occupation cap and margin comparison at e09a96f."""
from fractions import Fraction
from hashlib import sha256
import json
from math import ceil, factorial, floor
import subprocess

HEAD = "e09a96f04f6d1130171ab2c372572cb9d3d21579"
TOPIC = "topics/long-cycle-excedances/marked-regular-cutoff/"
FIXTURES = (
    ("b78513fc3ea36310093c02ada56cc88964b15303", "occupancy-results.json",
     "00befd96e78f74f1abbafcb8d3001faca30919b19fd869654fd92ebd4fff3e3d",
     (0, 2, 5, 18, 19, 71, 145)),
    ("a4f16eef6759df4fecfc59434b1efc759f59f5d9", "occupancy-200-results.json",
     "f4e2b69a188cd0b86c5f5aa8f356db4b6d4d06151647eb5cac8e8b94e9744d6d", range(9)),
    ("589dd310dce74697d7c21e52963a53de6cbd9d9f", "occupancy-adaptive-results.json",
     "2d404e0c8c0a5ea4527b77fee01e36ea0a6aa3730a7aacb522f7be96ff5f2b27", range(14)),
)
SCALE = 10**10


def blob(commit, name):
    return subprocess.check_output(["git", "show", f"{commit}:{TOPIC}{name}"])


def caps_from_split(row, reify):
    parameters, _, _, kernel, heads = reify(row, split=True)
    lower, upper, _, _, _, angle = parameters
    omitted = Fraction(kernel[0][16], SCALE) * 2 * 33**3
    retained = 2 * sum(Fraction(value, SCALE) for value in kernel[0][:16])
    uniform_gap = (retained + omitted) / 2
    tail_value = omitted / (1 - Fraction(11, 64) * uniform_gap / angle)**16
    load = Fraction(row["load_floor"])
    atom = max(upper / load * uniform_gap * (uniform_gap / angle)**(h - 1) / factorial(h)
               for h in range(floor(lower), floor(upper) + 1))
    tail = (0, tail_value, tail_value / angle, tail_value * uniform_gap / angle**2, omitted * atom)
    caps = [ceil(SCALE * (value + sum(head[i] for head in heads)))
            for i, value in enumerate(tail)]
    baseline = 1 if lower < 3 else Fraction(547, 500)
    return caps, floor(10**6 * (baseline - Fraction(sum(caps), SCALE)))


def main():
    generator = {"__name__": "review_reify"}
    exec(compile(blob(HEAD, "arithmetic/generate.py"), "generate.py", "exec"), generator)
    checked = 0
    for commit, filename, digest, indices in FIXTURES:
        data = blob(commit, filename)
        assert sha256(data).hexdigest() == digest
        rows = json.loads(data)["slabs"]
        for i in indices:
            row = rows[i]
            caps, margin = caps_from_split(row, generator["reify"])
            want = [row["costs_in_scale_units"][name] for name in generator["COSTS"]]
            assert caps == want, (filename, i, caps, want)
            assert margin == row["margin_floor_millionths"], (filename, i, margin)
            checked += 1
        print(filename, len(indices), "rows matched")
    print(checked, "rows with byte-verified fixtures and reconstructed cap ceilings")


if __name__ == "__main__":
    main()
