"""Check a Lean 4.37 export against one separately defined proposition."""
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "publication"))
from audit_export import Export, expect, unique_object

path, theorem, claim = sys.argv[1:]
target = tuple(theorem.split("."))
specification = tuple(claim.split("."))
digest = hashlib.sha256()
export = Export()
types = set()
found_definition = False
found_theorem = False
with Path(path).open("rb") as source:
    header = next(source)
    digest.update(header)
    meta = json.loads(header, object_pairs_hook=unique_object)["meta"]
    expect(meta["lean"] == {"version": "4.37.1", "githash":
           "6be762c4573d467cf3159beda61a8e74cc269a36"}, "incorrect Lean release")
    expect(meta["format"]["version"] == "3.1.0", "unknown format")
    expect(meta["exporter"] == {"name": "lean4export", "version": "3.1.0"},
           "unknown exporter")
    for line in source:
        digest.update(line)
        item = json.loads(line, object_pairs_hook=unique_object)
        export.read(item)
        if "const" in item and export.name(item["const"]["name"]) == specification:
            types.add(item["ie"])
        if "def" in item and export.name(item["def"]["name"]) == specification:
            found_definition = True
        if "thm" in item and export.name(item["thm"]["name"]) == target:
            expect(item["thm"]["type"] in types, "incorrect theorem type")
            found_theorem = True
export.finish()
expect(found_theorem and found_definition, "missing proof or specification")
closure = export.closure(target)
names = {name for group in closure for name in export.groups[group][0]}
expect(specification in names, "missing statement in dependency closure")
print(json.dumps({
    "meta": meta,
    "sha256": digest.hexdigest(),
    "declaration_count": len(export.declarations),
    "reachable_declarations": len(names),
    "axioms": sorted(".".join(k) for k in export.axioms.intersection(names)),
    "checked_type": f"{theorem} : {claim}",
}, indent=2))
