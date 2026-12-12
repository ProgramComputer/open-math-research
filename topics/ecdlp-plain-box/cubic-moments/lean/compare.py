"""Require the six exported theorem types to be the standalone specification constants."""
import json
from pathlib import Path
import sys

names = [()]
claims = {
    "CubicSolution.checkedRange": "BlindInterval.RangeMoment",
    "CubicSolution.checkedCritical": "BlindInterval.CriticalMoment",
    "CubicSolution.checkedNorm": "BlindInterval.NormClassification",
    "CubicSolution.checkedCollisions": "BlindInterval.CriticalCollisions",
    "CubicSolution.checkedTail": "BlindInterval.SexticTail",
    "CubicLowerSolution.checkedLower": "BlindInterval.LowerTail"
}
definitions, checked = set(), set()
references = {}
with Path(sys.argv[1]).open("rb") as src:
    for line in src:
        if not any(tag in line for tag in (b'"in":', b'"const":', b'"def":', b'"thm":')):
            continue
        obj = json.loads(line)
        if "in" in obj:
            v = obj.get("str", obj.get("num"))
            if obj["in"] != len(names):
                raise ValueError("unexpected name numbering")
            names.append(names[v["pre"]] + (str(v.get("str", v.get("i"))),))
        for tag in ("const", "def", "thm"):
            if tag not in obj:
                continue
            node = obj[tag]
            name = ".".join(names[node["name"]])
            if tag == "const" and name in claims.values():
                references[obj["ie"]] = name
            elif tag == "def" and name in claims.values():
                definitions.add(name)
            elif tag == "thm" and name in claims:
                if references.get(node["type"]) != claims[name]:
                    raise ValueError(f"unexpected statement for {name}")
                checked.add(name)
if checked != set(claims) or definitions != set(claims.values()):
    raise ValueError("missing theorem or specification")
for name, claim in claims.items():
    print(f"PASS: {name} has exact type {claim}.")
