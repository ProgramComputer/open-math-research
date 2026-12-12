import argparse, json, subprocess
from pathlib import Path
from roots import MASKS

p = argparse.ArgumentParser()
p.add_argument("roots", type=Path)
p.add_argument("folder", type=Path)
p.add_argument("families", type=int, nargs="*", default=list(MASKS))
a = p.parse_args()
here = Path(__file__).resolve().parent
a.folder.mkdir(parents=True, exist_ok=True)
exe = a.folder / "replay"
subprocess.run(["c++", "-O3", "-std=c++20", here / "replay.cpp", "-o", exe], check=True)
data = json.loads(a.roots.read_text())
for k in a.families:
    rows = sorted({tuple(t[2:]) for i, s, rs in data for t in rs if t[0] == k})
    input = "".join(" ".join(map(str, r)) + "\n" for r in rows)
    for cross in (0, 1):
        with (a.folder / f"{k}-{cross}.txt").open("w") as f:
            subprocess.run(
                [exe, *map(str, MASKS[k]), str(cross)],
                input=input,
                text=True,
                stdout=f,
                check=True,
            )
