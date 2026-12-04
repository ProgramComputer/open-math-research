"""Independently reconstruct Nanoda's declaration order from the Lean export."""
import hashlib
import json
from pathlib import Path
import sys

def check(lines):
    names = ['']
    order, digest = hashlib.sha256(), hashlib.sha256()
    targets = {60416: 'K6MiddleCert.exponential_arithmetic', 60423: 'K6MiddleCert.rounded_values',
               61082: 'K5MiddleCert.exponential_arithmetic', 61089: 'K5MiddleCert.rounded_values'}
    count = 0
    for line in lines:
        digest.update(line)
        if line.startswith(b'{"in":'):
            row = json.loads(line)
            part = row.get('str') or row['num']
            if row['in'] != len(names):
                raise ValueError('Name order mismatch')
            prefix = names[part['pre']]
            names.append((prefix + '.' if prefix else '') + str(part.get('str', part.get('i'))))
        elif line.startswith((b'{"thm":', b'{"def":', b'{"quot":', b'{"inductive":', b'{"axiom":', b'{"opaque":')):
            tag, data = next(iter(json.loads(line).items()))
            group = data['types'] + data['ctors'] + data['recs'] if tag == 'inductive' else [data]
            for member in group:
                n = member['name']
                order.update(("Ptr { raw: %d, ph: PhantomData<&nanoda_lib::name::Name<'_>> }\n" % n).encode())
                if count in targets:
                    if tag != 'thm' or names[n] != 'LongCycleFinite.' + targets[count] + '._proof_1_1':
                        raise ValueError((count, tag, names[n]))
                    print(count, names[n])
                count += 1
    if count != 572831 or digest.hexdigest() != '55aee3352a8f8d61ac21ea9904a9485731b4bb7cd7fdec65a3be7a980ab774de':
        raise ValueError('Wrong export')
    if order.hexdigest() != 'e06b6c49dafa4e77722485ec1726bbd4dad90688d6f126caa3ad4355ec618d08':
        raise ValueError('Wrong declaration order')
    print(count, digest.hexdigest(), order.hexdigest())

if __name__ == '__main__':
    with Path(sys.argv[1]).open('rb') as stream:
        check(stream)
