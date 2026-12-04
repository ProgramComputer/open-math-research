"""Check exact coverage from the successful workers of one or more runs."""
import hashlib
import json
from pathlib import Path
import sys
import zipfile

EXPORT = '55aee3352a8f8d61ac21ea9904a9485731b4bb7cd7fdec65a3be7a980ab774de'
N = 572831
ORDER = 'e06b6c49dafa4e77722485ec1726bbd4dad90688d6f126caa3ad4355ec618d08'
ARITHMETIC = {60416, 60423, 61082, 61089}


def verify(directory):
    receipt = json.loads((directory / 'workers.json').read_text())
    hashes = set()
    covered = bytearray(N)
    for a in receipt:
        z = directory / (str(a['artifact']) + '.zip')
        if hashlib.sha256(z.read_bytes()).hexdigest() != a['sha256']:
            raise ValueError(f'Zip digest mismatch in {z}')
        with zipfile.ZipFile(z) as f:
            if sorted(f.namelist()) != ['checked.txt', 'export.sha256', 'nanoda.json', 'order.sha256']:
                raise ValueError(f'Unexpected receipt contents in {z}')
            if f.read('export.sha256').decode().split()[0] != EXPORT:
                raise ValueError('Different proof export')
            hashes.add(f.read('order.sha256').decode().split()[0])
            cfg = json.loads(f.read('nanoda.json'))
            if (cfg['nat_extension'] is not True or cfg['string_extension'] is not True
                    or cfg['unpermitted_axiom_hard_error'] is not True
                    or cfg['unsafe_permit_all_axioms'] is not False
                    or set(cfg['permitted_axioms']) != {'propext', 'Classical.choice', 'Quot.sound'}):
                raise ValueError('Unexpected axiom policy')
            entries = list(map(int, f.read('checked.txt').splitlines()))
        offset, stride = a['offset'], a['stride']
        mode = a['mode']
        if mode not in ('all', 'ordinary', 'arithmetic') or not 0 <= offset < stride:
            raise ValueError('Invalid job')
        expected = [i for i in range(offset, N, stride)
                    if mode == 'all' or (i in ARITHMETIC) == (mode == 'arithmetic')]
        if not entries or entries != expected:
            raise ValueError(f'Wrong declaration list for {z}')
        for i in entries:
            if covered[i]:
                raise ValueError(f'Duplicate declaration {i}')
            covered[i] = 1
    if hashes != {ORDER} or not all(covered):
        raise ValueError(f'Inconsistent order or missing declarations: {covered.count(0)} missing')
    return dict(declarations=N, workers=len(receipt), order_sha256=hashes.pop(), export_sha256=EXPORT)


if __name__ == '__main__':
    print(json.dumps(verify(Path(sys.argv[1])), indent=2))
