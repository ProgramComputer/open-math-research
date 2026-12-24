"""Build in import order, keeping a log for each module."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import os
from pathlib import Path
import re
import subprocess

def path(module, suffix):
    return Path(module.replace(".", "/") + suffix)

imports = {}

def visit(module):
    if module in imports:
        return
    src = path(module, ".lean").read_text()
    imports[module] = [d for d in re.findall(r"^import ([A-Za-z0-9_.]+)", src, re.M)
                       if path(d, ".lean").is_file()]
    for dep in imports[module]:
        visit(dep)

for name in ("VerifiedRepair", "SwitchCoreAudit", "SwitchAudit", "TriangleStatementAudit"):
    visit(name)
own = {p.stem for p in Path(".").glob("*.lean") if p.name != "Imports.lean"}
if own != set(imports).intersection(own):
    raise SystemExit("Unexpected first-party source outside the build")

Path("logs").mkdir()
def build(name):
    log = Path("logs", name + ".log")
    command = ["lean"]
    if name in own:
        command += ["-DwarningAsError=true"]
    command += ["-o", path(name, ".olean"), path(name, ".lean")]
    with log.open("w") as stream:
        result = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT)
    contents = log.read_text()
    if result.returncode or "sorryAx" in contents:
        print(contents)
        raise SystemExit(f"Failure building {name}")
    print("Built", name, flush=True)

ready = set()
active = {}
workers = int(os.environ.get("BUILD_JOBS", "2"))
with ThreadPoolExecutor(workers) as pool:
    while len(ready) < len(imports):
        for module, deps in imports.items():
            if len(active) == workers:
                break
            if module in ready or module in active.values():
                continue
            if ready.issuperset(deps):
                active[pool.submit(build, module)] = module
        if not active:
            raise SystemExit("Unresolved dependency cycle")
        for task in wait(active, return_when=FIRST_COMPLETED).done:
            task.result()
            ready.add(active.pop(task))

reports = {}
for module in sorted(own):
    for m in re.finditer(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",
                         Path("logs", module + ".log").read_text(), re.M):
        reports[m[1]] = set(m[2].split(", "))
for name in ("TuzaJoint.stageTheorem", "TuzaJoint.verifiedRepair", "TuzaJoint.direct", "TuzaJoint.repaired", "TuzaJoint.jointRepair",
             "TuzaJoint.uniformRepair", "TuzaJoint.balance", "TuzaUniform.Bridge.switch_cover"):
    if name not in reports:
        raise SystemExit(f"Missing axiom report for {name}")
for name, axioms in reports.items():
    if axioms - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(f"Unexpected axioms for {name}: {axioms}")
    print(name, sorted(axioms))
print(f"Built {len(ready)} modules, including {len(own)} project modules. "
      f"Checked {len(reports)} axiom reports.")
