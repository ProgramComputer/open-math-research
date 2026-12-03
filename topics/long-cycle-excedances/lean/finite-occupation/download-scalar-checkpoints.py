"""Stage specifically selected scalar artifacts from pinned hosted producers."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import time
from tempfile import TemporaryDirectory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    repository = os.environ["GITHUB_REPOSITORY"]
    sources = json.loads(os.environ["FINITE_PRIOR_SCALAR_PRODUCERS"])
    seen = set()
    for producer in sources:
        run = producer["run"]
        commit = producer["commit"]
        artifacts = producer["artifacts"]
        if not re.fullmatch(r"[0-9]+",run) or not re.fullmatch(r"[0-9a-f]{40}",commit):
            raise ValueError(f"Unexpected producer identity {producer}")
        actual = subprocess.check_output(["gh","run","view",run,"--repo",repository,
                            "--json","headSha","--jq",".headSha"],text=True).strip()
        if actual!=commit:
            raise ValueError(f"Different head for scalar run {run}")
        for artifact in artifacts:
            if artifact in seen or not re.fullmatch(r"scalar-(?:repair-[0-9]+-)?[0-9]+",artifact):
                raise ValueError(f"Unexpected or repeated scalar artifact {artifact}")
            for delay in (0, 5, 15, 30):
                time.sleep(delay)
                with TemporaryDirectory(dir=args.output) as tmp:
                    target = Path(tmp)/artifact
                    result = subprocess.run(["gh","run","download",run,"--repo",repository,
                                    "--name",artifact,"--dir",str(target)])
                    if result.returncode == 0:
                        target.rename(args.output/artifact)
                        break
            result.check_returncode()
            seen.add(artifact)
            print(f"Selected scalar artifact {run}/{artifact} from {commit}",flush=True)


if __name__ == "__main__":
    main()
