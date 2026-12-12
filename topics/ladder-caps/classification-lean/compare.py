"""Check the direct type of the exported theorem against the separate specification."""
import argparse
import json
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("export", type=Path)
parser.add_argument("--theorem", default="FiniteLadderCap.intended")
parser.add_argument("--statement", default="FiniteLadderCap.Intended.statement")
args = parser.parse_args()
names = [()]
expected = tuple(args.statement.split("."))
actual = tuple(args.theorem.split("."))
constant_ids = set()
definition_seen = False
matched = False
with args.export.open('rb') as source:
    for line in source:
        if not (line.startswith(b'{"in":') or b'"const":' in line or
                b'"def":' in line or b'"thm":' in line or b'"in":' in line):
            continue
        obj = json.loads(line)
        if "in" in obj:
            val = obj.get("str", obj.get("num"))
            assert obj["in"] == len(names)
            names.append(names[val["pre"]] + (val.get("str", val.get("i")),))
        if "const" in obj and names[obj["const"]["name"]] == expected:
            constant_ids.add(obj["ie"])
        if "def" in obj and names[obj["def"]["name"]] == expected:
            definition_seen = True
        if "thm" in obj and names[obj["thm"]["name"]] == actual:
            if obj["thm"]["type"] not in constant_ids:
                raise ValueError("exported theorem does not have the specified type")
            matched = True
if not (definition_seen and matched):
    raise ValueError("expected definition or theorem absent")
print(f"PASS: {args.theorem} has exact type {args.statement}.")
