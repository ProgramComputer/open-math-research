"""Generate exact amplitude and minor residue certificates for both contour ranges."""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "lower-aspect-13"))
import check_minor
import generate_amplitude


RANGES = (
    (1000, 15, 56, 200, 173),
    (3001, 16, 167, 249, 199),
)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?")
    args = parser.parse_args()
    modules = []
    if args.output is not None:
        args.output.mkdir(parents=True, exist_ok=True)
    for floor, aspect, first, last, height in RANGES:
        prefix = f"MidAspect{aspect}"
        name = f"mid_aspect{aspect}"
        print(f"Old size ≥ {floor}, aspect ≥ {aspect}, cutoff {first}–{last}, height ≤ {height}")
        generate_amplitude.generate(generate_amplitude.ContourRange(
            floor, aspect, Fraction(19, 2), (first, last, 0, 2 * height), prefix, name,
        ), args.output)
        check_minor.generate(check_minor.ResidueRange(floor, aspect, 4, (first, last, 5, height), name),
                             args.output / f"{prefix}Minor.lean" if args.output is not None else None)
        modules.extend((f"{prefix}AllBoxes", f"{prefix}Minor"))
    if args.output is not None:
        (args.output / "MidAspectAllBoxes.lean").write_text(
            "".join(f"import {module}\n" for module in modules))


if __name__ == "__main__":
    main()
