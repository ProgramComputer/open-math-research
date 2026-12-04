"""Rerun each published job sequentially and compare the generated receipts."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import zipfile

here = Path(__file__).resolve().parent
coverage = here / 'coverage'
work = Path(sys.argv[1]).resolve()
subprocess.run([sys.executable, '-I', here / 'verify-coverage.py', coverage], check=True)
subprocess.run([sys.executable, '-I', here / 'check-order.py', work / 'solution.ndjson'], check=True)
patch = here / 'opaque-theorems.patch'
if hashlib.sha256(patch.read_bytes()).hexdigest() != '9e7aaee3b6c36b987af64954246f59c38d1b6d02be88d52418b6df0b11f91153':
    raise ValueError('Unexpected opacity patch')
for a in json.loads((coverage / 'workers.json').read_text()):
    target = work / ('receipt-' + str(a['artifact']))
    if not target.exists():
        offset = str(a['offset'])
        subprocess.run(['bash', here / 'replay-lane.sh', offset, str(a['stride']), a['mode']],
                       cwd=work, check=True)
        (work / ('lane-' + offset)).rename(target)
    with zipfile.ZipFile(coverage / (str(a['artifact']) + '.zip')) as z:
        for name in z.namelist():
            if (target / name).read_bytes() != z.read(name):
                raise ValueError((target, name))
print('Every regenerated receipt matches the publication record.')
