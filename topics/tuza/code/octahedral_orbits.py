#!/usr/bin/env python3
"""Quotient residual contacts by private-graph and four-cycle automorphisms."""
import argparse
import json
from collections import defaultdict
from itertools import permutations
from pathlib import Path
from link_census import decode_graph6


def quotient(records):
    autos = {}
    cycle = {(0, 2), (0, 3), (1, 2), (1, 3)}
    cp = [p for p in permutations(range(4))
          if {tuple(sorted((p[x], p[y]))) for x, y in cycle} == cycle]
    groups = defaultdict(list)
    for r in records:
        g = r['private_graph6']
        if g not in autos:
            a = decode_graph6(g)
            edges = {(b, c) for c in range(6) for b in range(c) if a[b] >> c & 1}
            autos[g] = [p for p in permutations(range(6))
                        if {tuple(sorted((p[b], p[c]))) for b, c in edges} == edges]
        c = r['contacts']
        key = min(tuple(-1 if c[q[i]] < 0 else p[c[q[i]]] for i in range(4))
                  for p in autos[g] for q in cp)
        groups[(g, key)].append(r)
    orbits = [dict(private_graph6=g, contacts=list(c), multiplicity=len(rows),
                   private_edges=rows[0]['private_edges'])
              for (g, c), rows in sorted(groups.items())]
    return {'residual_orbits': len(orbits), 'residual_labeled_patterns': len(records),
            'orbits': orbits}


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('input', type=Path)
    p.add_argument('output', type=Path)
    a = p.parse_args()
    result = quotient(json.loads(a.input.read_text())['residual'])
    a.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k:v for k,v in result.items() if k != 'orbits'}))
