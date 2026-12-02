#!/usr/bin/env python3
"""Independent matching-first check of the order-11 WKE census.

Does not import the submitted census implementation. Uses only the standard
library. Exact arithmetic throughout; nauty geng supplies isomorph rejection.
"""

import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import subprocess


def read_graph6(record):
    chars = [ord(c) - 63 for c in record.strip()]
    assert chars and 0 <= chars[0] < 63
    n = chars[0]
    assert len(chars) == 1 + (n * (n - 1) // 2 + 5) // 6
    adj = [set() for _ in range(n)]
    position = 0
    for v in range(n):
        for u in range(v):
            if chars[1 + position // 6] & (1 << (5 - position % 6)):
                adj[u].add(v)
                adj[v].add(u)
            position += 1
    return adj


def edges(adj):
    return tuple((u, v) for u in range(len(adj)) for v in sorted(adj[u]) if u < v)


def check_witness(adj, witness):
    if witness is None:
        return
    q = witness['Q']
    matching = {tuple(sorted(e)) for e in witness['M']}
    all_edges = set(edges(adj))
    assert len(q) == len(set(q)) <= len(matching)
    assert set(q) <= set(range(len(adj)))
    assert len(matching) == len(witness['M'])
    assert matching <= all_edges
    endpoints = [v for e in matching for v in e]
    assert len(endpoints) == len(set(endpoints))
    assert all(u in q or v in q or (u, v) in matching for u, v in all_edges)


def all_matchings(adj):
    """Enumerate by the fate of the least available vertex, edges first."""
    def generate(available, chosen):
        if not available:
            yield tuple(chosen)
            return
        v = min(available)
        rest = available - {v}
        for w in sorted(adj[v] & rest):
            yield from generate(rest - {w}, chosen + [(min(v,w), max(v,w))])
        yield from generate(rest, chosen)
    return generate(frozenset(range(len(adj))), [])


def matching_first_wke(adj):
    """Enumerate M; branch on uncovered edges to find a cover of H-M.

    For fixed M, a qualifying Q is exactly a vertex cover of H-M of
    cardinality at most |M|. Every matching is generated once, and the
    two branches at any uncovered edge are exhaustive for vertex covers.
    """
    ee = edges(adj)
    incident = [0] * len(adj)
    for i, (u, v) in enumerate(ee):
        incident[u] |= 1 << i
        incident[v] |= 1 << i
    index = {e:i for i,e in enumerate(ee)}

    @lru_cache(None)
    def cover(remaining, budget):
        if not remaining:
            return ()
        if not budget:
            return None
        bit = remaining & -remaining
        u, v = ee[bit.bit_length() - 1]
        for vertex in (u, v):
            result = cover(remaining & ~incident[vertex], budget - 1)
            if result is not None:
                return (vertex,) + result
        return None

    total = 0
    for mm in all_matchings(adj):
        total += 1
        remaining = (1 << len(ee)) - 1
        for e in mm:
            remaining &= ~(1 << index[e])
        qq = cover(remaining, len(mm))
        if qq is not None:
            witness = {'M': mm, 'Q': qq}
            check_witness(adj, witness)
            return True, total
    return False, total


def graph_from_edges(n, ee):
    adj = [set() for _ in range(n)]
    for u, v in ee:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def templates():
    vertices = list(combinations(range(5), 2))
    p = graph_from_edges(10, [(i,j) for i,j in combinations(range(10),2)
                             if set(vertices[i]).isdisjoint(vertices[j])])
    ee = [(i,j) for base in (0,4) for i,j in combinations(range(base,base+4),2)
          if (i,j) not in ((0,1),(4,5))]
    ee += [(0,8),(1,8),(4,9),(5,9),(8,9)]
    r = graph_from_edges(10, ee)
    rr = graph_from_edges(11, [e for e in ee if e != (8,9)] + [(8,10),(9,10)])
    return {'Petersen':p, 'R':r, 'R_bridge_subdivision':rr}


def triangle_counts(adj):
    return [sum(w in adj[u] for u,w in combinations(sorted(adj[v]),2))
            for v in range(len(adj))]


def triangle_signatures(adj):
    counts = triangle_counts(adj)
    return Counter(tuple(sorted(counts[v] for v in triangle))
                   for triangle in combinations(range(len(adj)),3)
                   if all(v in adj[u] for u,v in combinations(triangle,2)))


def isomorphism(source, target):
    if len(source) != len(target):
        return None
    n = len(source)
    ts, tt = triangle_counts(source), triangle_counts(target)
    invariants_s = [(len(source[v]),ts[v],sorted(len(source[w]) for w in source[v]))
                    for v in range(n)]
    invariants_t = [(len(target[v]),tt[v],sorted(len(target[w]) for w in target[v]))
                    for v in range(n)]
    choices = [[w for w in range(n) if invariants_s[v] == invariants_t[w]]
               for v in range(n)]
    order = sorted(range(n),key=lambda v:len(choices[v]))
    mapping = {}
    used = set()
    def visit(k):
        if k == n:
            return dict(mapping)
        v = order[k]
        for w in choices[v]:
            if w in used or any((u in source[v]) != (t in target[w])
                                for u,t in mapping.items()):
                continue
            mapping[v] = w
            used.add(w)
            result = visit(k+1)
            if result is not None:
                return result
            used.remove(w)
            del mapping[v]
        return None
    return visit(0)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--geng', type=Path, required=True)
    parser.add_argument('--max-order', type=int, default=11)
    parser.add_argument('--topic',type=Path,default=Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    rows = [json.loads(line) for line in
            (args.topic/'results/link-witnesses.jsonl').read_text().splitlines()]
    assert len({r['graph6'] for r in rows}) == len(rows)
    submitted = {r['graph6']:r for r in rows if r['order'] <= args.max_order}
    seen = set()
    by_order = []
    exceptional = []
    matching_searches = 0
    for n in range(1,args.max_order+1):
        output = subprocess.run([str(args.geng),'-cq','-D3',str(n)],
                                check=True,capture_output=True,text=True).stdout
        records = output.splitlines()
        bad = []
        for record in records:
            adj = read_graph6(record)
            assert len(adj) == n and max(map(len,adj)) <= 3
            reachable = {0}
            while True:
                new = reachable | set().union(*(adj[v] for v in reachable))
                if new == reachable:
                    break
                reachable = new
            assert len(reachable) == n
            assert record not in seen
            seen.add(record)
            row = submitted[record]
            assert row['order'] == n
            check_witness(adj,row['wke'])
            verdict, searched = matching_first_wke(adj)
            matching_searches += searched
            assert verdict == (row['wke'] is not None), record
            if not verdict:
                bad.append(record)
                descriptions = []
                for name, template in templates().items():
                    mapping = isomorphism(adj,template)
                    if mapping is not None:
                        descriptions.append({'name':name,'census_to_template':mapping})
                assert len(descriptions) == 1
                exceptional.append({'graph6':record,'order':n,
                    'matching_count':searched,'identity':descriptions[0],
                    'triangle_signatures':{str(k):v for k,v in triangle_signatures(adj).items()}})
        by_order.append({'order':n,'connected_subcubic':len(records),'non_wke':len(bad)})
        print(json.dumps(by_order[-1]),flush=True)
    assert seen == set(submitted)
    result = {'method':'matching enumeration plus branching vertex cover of H-M',
              'generator_command':'geng -cq -D3 n',
              'max_order':args.max_order,'row_count':len(seen),
              'matching_candidates_checked':matching_searches,
              'counts':by_order,'non_wke':exceptional,
              'formal_verification':'None: no Lean or Rocq theorem checked',
              'enumeration_limit':'Completeness up to isomorphism relies on nauty geng.'}
    (args.topic/'review/independent-link-results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'verified_rows':len(seen),'matching_candidates':matching_searches,
                      'exceptions':[x['graph6'] for x in exceptional]}),flush=True)


if __name__ == '__main__':
    main()
