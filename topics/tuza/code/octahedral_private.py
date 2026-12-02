#!/usr/bin/env python3
"""Screen the specific six-private-vertex deficiency bottleneck.

This does not certify a full local classification up to isomorphism of the
whole graph, nor a degree-eleven theorem. It records residual configurations.
"""
import argparse
import json
import subprocess
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from link_census import decode_graph6, matching_oracle, wke


def screen(geng):
    raw = subprocess.run([str(geng), "-q", "-D4", "6"], capture_output=True, text=True, check=True)
    counts = Counter()
    residual = []
    for g6 in raw.stdout.splitlines():
        ba = decode_graph6(g6)
        bm = matching_oracle(ba)
        nu = len(bm(63))
        if nu == 3:
            continue  # The direct perfect-matching argument handles every contact pattern.
        # On this branch every candidate has a nonperfect maximum matching.
        for contacts in product(range(-1, 6), repeat=4):
            freq = Counter(b for b in contacts if b >= 0)
            if any(ba[b].bit_count() + freq[b] > 4 for b in range(6)):
                continue
            # Label the link as h=0, common vertices=1..4, private=5..10.
            la = [0] * 11
            es = [(0, c) for c in range(1, 5)]
            es += [(c, d) for c in (1, 2) for d in (3, 4)]
            es += [(5+b, 5+d) for b, d in combinations(range(6), 2) if ba[b] >> d & 1]
            es += [(1+c, 5+b) for c, b in enumerate(contacts) if b >= 0]
            for a, b in es:
                la[a] |= 1 << b
                la[b] |= 1 << a
            reached = 1
            while True:
                nxt = reached
                for v in range(11):
                    if reached >> v & 1:
                        nxt |= la[v]
                if nxt == reached:
                    break
                reached = nxt
            if reached != 2047:
                continue
            counts['connected_link_patterns'] += 1
            noncontact = [b for b in range(6) if b not in freq]
            if nu == 2 and any(len(bm(63 ^ (1 << b) ^ (1 << d))) == 2
                               for b, d in combinations(noncontact, 2)):
                counts['two_unmatched_noncontacts'] += 1
                continue
            witness = wke(la)
            if witness is not None:
                counts['wke_neighbor_link'] += 1
                continue
            counts['residual'] += 1
            residual.append({'private_graph6':g6, 'contacts':contacts,
                             'private_matching_number':nu,
                             'private_edges':[(b,d) for b,d in combinations(range(6),2) if ba[b] >> d & 1]})
    return {'counts':dict(counts), 'residual':residual,
            'scope':'B up to isomorphism, labeled common contacts; duplicates under larger automorphism group retained'}


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--geng',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True)
    a=p.parse_args()
    r=screen(a.geng)
    a.output.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps(r['counts']))
