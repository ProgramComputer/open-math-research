"""Regenerate the four occupation certificates used by the mixed determinant proof."""
from argparse import ArgumentParser
from pathlib import Path
import json
import runpy
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ARITHMETIC = HERE.parent / "marked-regular-cutoff/arithmetic/generate.py"


def generate(output):
    arithmetic = runpy.run_path(str(ARITHMETIC))
    rows = json.loads((HERE/"occupation-slabs.json").read_text())
    output.mkdir(parents=True,exist_ok=True)
    with TemporaryDirectory() as tmp:
        scratch=Path(tmp)
        for name,row in rows.items():
            existing=name.startswith("OccupationSlab")
            index=int(name.removeprefix("OccupationSlab")) if existing else 0
            arithmetic["emit"](index,row,scratch,cached=True,split=True)
            text=(scratch/f"OccupationSlab{index:03d}.lean").read_text()
            if not existing:
                original="OpenMathResearch.LongCycleExcedances.OccupationCertificate.Row000"
                if text.count(original)!=2:
                    raise ValueError("The generated certificate namespace changed")
                text=text.replace(original,"OpenMathResearch.LongCycleExcedances.OccupationCertificate.ProjectionTen")
            (output/(name+".lean")).write_text(text)
    return rows


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    generate(args.output)
