"""Apply one authenticated signed batch to original interlacing, checking the exact slab and gap sources."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import json
import subprocess
import sys
import time

from check_physical_phases import entrances
from generate_physical_windows import HERE


def download(artifact, output):
    for delay in (0, 4, 12, 30, 60):
        time.sleep(delay)
        with output.open("wb") as stream:
            result = subprocess.run(["gh", "api",
                f"repos/ProgramComputer/open-math-research/actions/artifacts/{artifact['id']}/zip"],
                stdout=stream)
        if result.returncode == 0:
            break
    result.check_returncode()
    if sha256(output.read_bytes()).hexdigest()!=artifact["sha256"]:
        raise ValueError(f"Unexpected archive digest for {artifact['id']}")


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("batch",help="entry in physical-root-batches.json")
    parser.add_argument("project",type=Path,help="project with the verified original analytic transfer")
    parser.add_argument("--arithmetic-tree",type=Path,required=True)
    args=parser.parse_args()
    inputs=json.loads((HERE/"physical-root-batches.json").read_text())
    batch=inputs["batches"][args.batch]
    cutoffs=batch["cutoffs"]
    rows=json.loads((HERE/"occupancy-physical-results.json").read_text())["slabs"]
    row_ids=sorted({i for _,k,_,_,_,_,i in entrances(rows) if k in cutoffs})
    print("Cutoffs",cutoffs,"requiring slab IDs",row_ids,flush=True)
    with TemporaryDirectory() as directory:
        root=Path(directory)
        scalars=root/"scalars"
        scalars.mkdir()
        for i in row_ids:
            record=inputs["slabs"][str(i)]
            zip_path=root/f"{i}.zip"
            download(record,zip_path)
            module=f"OccupationSlab{i:03d}"
            with ZipFile(zip_path) as packed:
                for ext in (".lean",".json",".olean"):
                    name=module+ext
                    hits=[member for member in packed.namelist() if Path(member).name==name]
                    if len(hits)!=1:
                        raise ValueError(f"Missing or ambiguous scalar input {name}")
                    (scalars/name).write_bytes(packed.read(hits[0]))
        signed=root/"signed.zip"
        compile_signs = batch.get("signs") == "compile"
        if not compile_signs:
            download(batch,signed)
        subprocess.run([sys.executable,"-Bu",str(HERE/"verify_ranges.py"),"physical",str(args.project),
                        "--arithmetic-tree",str(args.arithmetic_tree),"--bundle",str(scalars),
                        "--split-from","169","--only",*map(str,row_ids)],check=True)
        command=[sys.executable,"-Bu",str(HERE/"verify_physical_join.py"),str(cutoffs[0]),str(args.project),
                 "--used-rows"]
        if not compile_signs:
            command += ["--signed-zip",str(signed),"--signed-sha256",batch["sha256"]]
        if len(cutoffs)>1:
            command+=["--also-cutoffs",*map(str,cutoffs[1:])]
        subprocess.run(command,check=True)


if __name__=="__main__":
    main()
