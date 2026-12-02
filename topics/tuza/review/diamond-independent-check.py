#!/usr/bin/env python3
"""Independent matching-first diamond-side and fixed-pair core check.

Standard library only. Imports no submitted code. Checks geng coverage against
all labelled graphs, computes matching-first side profiles, and combines them
with exhaustive core packings/covers for the fixed marked pair {0,1}.
"""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from pathlib import Path
import subprocess
import time


def require(ok, message):
    if not ok:
        raise ValueError(message)


def g6_edges(s, n):
    chars = [ord(c) - 63 for c in s]
    require(chars[0] == n and len(chars) == 1 + (n*(n-1)//2+5)//6, 'bad graph6')
    result, k = set(), 0
    for b in range(n):
        for a in range(b):
            if chars[1+k//6] >> (5-k%6) & 1:
                result.add((a,b))
            k += 1
    return frozenset(result)


def matchings(n, ee):
    adj = [set() for _ in range(n)]
    for a,b in ee:
        adj[a].add(b); adj[b].add(a)
    def walk(available):
        if not available:
            yield ()
            return
        a = min(available)
        other = available - {a}
        for b in sorted(adj[a] & other):
            for rest in walk(other - {b}):
                yield ((a,b),) + rest
        yield from walk(other)
    return walk(frozenset(range(n)))


def covers(ee, selectable):
    """Minimum vertex cover restricted to selectable vertices; branch on edges."""
    ee = tuple(sorted(ee))
    incident = {v: sum(1<<i for i,e in enumerate(ee) if v in e) for v in selectable}
    @lru_cache(None)
    def solve(mask):
        if not mask:
            return ()
        i = (mask & -mask).bit_length()-1
        best = None
        for v in ee[i]:
            if v not in selectable:
                continue
            rest = solve(mask & ~incident[v])
            if rest is not None and (best is None or 1+len(rest) < len(best)):
                best = (v,) + rest
        return best
    return ee, solve


def wke(n, ee):
    ee, vc = covers(ee, set(range(n)))
    full = (1<<len(ee))-1
    idx = {e:i for i,e in enumerate(ee)}
    for mm in matchings(n,ee):
        qq = vc(full ^ sum(1<<idx[e] for e in mm))
        if qq is not None and len(qq) <= len(mm):
            return mm, qq
    return None


def profile(n, ee):
    """Enumerate M first; find the cheapest private Q for each covered-tip mask."""
    ee, vc = covers(ee, set(range(n)))
    full = (1<<len(ee))-1
    idx = {e:i for i,e in enumerate(ee)}
    best = [99]*16
    witnesses = [None]*16
    for mm in matchings(n+2,ee):
        tip_used = sum(1<<j for j in range(2) if any(n+j in e for e in mm))
        removed = sum(1<<idx[e] for e in mm)
        for covered in range(4):
            tip_removed = sum(1<<i for i,e in enumerate(ee)
                              if any(covered>>j&1 and n+j in e for j in range(2)))
            qq = vc(full & ~removed & ~tip_removed)
            if qq is None:
                continue
            value = len(qq)-len(mm)
            for spent in range(4):
                if spent & tip_used:
                    continue
                i = 4*spent+covered
                if value < best[i]:
                    best[i], witnesses[i] = value, (mm,qq)
    for i,(mm,qq) in enumerate(witnesses):
        spent,covered = divmod(i,4)
        require(len({v for e in mm for v in e}) == 2*len(mm), 'nonmatching')
        require(not any(spent>>j&1 and n+j in e for e in mm for j in range(2)), 'spent tip reused')
        require(set(qq) <= set(range(n)) and len(set(qq)) == len(qq), 'bad private Q')
        require(all(e in mm or any(v in qq for v in e) or
                    any(covered>>j&1 and n+j in e for j in range(2)) for e in ee), 'uncovered side edge')
    return tuple(best), witnesses


def attached(n, ee, ct):
    adj = [set() for _ in range(n)]
    for a,b in ee:
        adj[a].add(b); adj[b].add(a)
    if any(len(adj[i])+ct.count(i) > 4 for i in range(n)):
        return False
    reached = set(ct)-{-1}
    while True:
        nxt = reached | set().union(*(adj[v] for v in reached))
        if nxt == reached:
            return len(reached) == n
        reached = nxt


def graph_classes(geng,n):
    records = ['?'] if not n else subprocess.check_output([str(geng),'-q','-D4',str(n)],text=True).splitlines()
    pairs = tuple(combinations(range(n),2)); idx = {e:i for i,e in enumerate(pairs)}
    require(len(records) == len(set(records)), 'duplicate generator rows')
    expected = {m for m in range(1<<len(pairs))
                if all(sum(m>>i&1 for i,e in enumerate(pairs) if v in e) <= 4 for v in range(n))}
    covered = set(); result = []
    for s in records:
        ee = g6_edges(s,n)
        orbit = {sum(1<<idx[tuple(sorted((p[a],p[b])))] for a,b in ee)
                 for p in permutations(range(n))}
        require(not orbit & covered and orbit <= expected, 'bad generator classes')
        covered |= orbit; result.append((s,ee))
    require(covered == expected, 'incomplete generator coverage')
    return result,len(covered)


def core_table():
    ee = tuple(e for e in combinations(range(6),2) if e != (4,5))
    idx = {e:i for i,e in enumerate(ee)}
    ts = tuple(t for t in combinations(range(6),3) if set(combinations(t,2)) <= set(ee))
    masks = [sum(1<<idx[e] for e in combinations(t,2)) for t in ts]
    states = {0:()}
    for j,mask in enumerate(masks):
        for used,packing in tuple(states.items()):
            if not used & mask:
                states[used|mask] = packing+(j,)
    target = [m for t,m in zip(ts,masks) if set(t)&{0,1}]
    outside = sum(1<<i for i,e in enumerate(ee) if not set(e)&{0,1})
    boundary = lambda mask,z: sum(1<<j for j in range(2) if mask>>idx[z,4+j]&1)
    costs = [99]*256; witness = [None]*256
    for cover in range(1<<len(ee)):
        if not all(cover & t for t in target):
            continue
        for used,packing in states.items():
            if used & outside & ~cover:
                continue
            a = 4*boundary(used,0)+boundary(cover,0)
            b = 4*boundary(used,1)+boundary(cover,1)
            value = cover.bit_count()-2*len(packing)
            i = 16*a+b
            if value < costs[i]:
                costs[i] = value
                witness[i] = ([ts[j] for j in packing], [e for j,e in enumerate(ee) if cover>>j&1])
    return ee,costs,witness,len(states)


def check_pair(ee,packing,cover):
    cover = {tuple(sorted(e)) for e in cover}; used = set()
    require(cover <= ee and len(cover) <= 2*len(packing), 'bad pair cover cost')
    for t in packing:
        require(len(set(t)) == 3, 'bad triangle')
        te = set(combinations(sorted(t),2))
        require(te <= ee and not te & used, 'bad pair packing'); used |= te
    require(all(set(e)&{0,1} or e in cover for e in used), 'spent edge outside centers')
    for z in (0,1):
        neighbors = {b if a == z else a for a,b in ee if z in (a,b)}
        for a,b in combinations(sorted(neighbors),2):
            if (a,b) in ee:
                require(bool({tuple(sorted((z,a))),tuple(sorted((z,b))),(a,b)}&cover), 'uncovered marked triangle')


def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--geng',type=Path,required=True)
    ap.add_argument('--scratch',type=Path,help='optional comparison with submitted scratch JSON files')
    args = ap.parse_args(); start = time.monotonic(); counts = Counter(); classes = []
    examples = {}; legacy = Counter(); by_order = []; wke_positive = 0
    for n in range(7):
        graphs,labelled = graph_classes(args.geng,n); accepted = nonwke = 0
        for s,ee in graphs:
            for ct in product(range(-1,n),repeat=2):
                if not attached(n,ee,ct):
                    continue
                accepted += 1
                side = ee | frozenset((v,n+j) for j,v in enumerate(ct) if v >= 0)
                full_link = side | frozenset(e for e in combinations(range(n,n+5),2) if e != (n,n+1))
                pp,pw = profile(n,side); counts[pp] += 1
                examples[pp] = (n,s,ct,side,pw)
                ww = wke(n+5,full_link)
                if ww is not None:
                    mm,qq = ww
                    require(all(e in mm or set(e)&set(qq) for e in full_link), 'bad WKE witness')
                    wke_positive += 1
                    continue
                if n >= 2:
                    legacy[pp] += 1
                nonwke += 1
        by_order.append({'n':n,'classes':len(graphs),'labelled_degree_le4':labelled,
                         'admissible_patterns':accepted,'non_wke_patterns':nonwke})
        print(json.dumps(by_order[-1]),flush=True)
    maximal = sorted(p for p in counts if not any(p != q and all(a<=b for a,b in zip(p,q)) for q in counts))
    comparison_hashes = {}
    if args.scratch:
        submitted = json.loads((args.scratch/'diamond-profiles.json').read_text())
        require({tuple(r['profile']):r['count'] for r in submitted} == legacy, 'legacy profiles differ')
        submitted_all = json.loads((args.scratch/'diamond-all-profiles.json').read_text())
        require({tuple(r['profile']):r['count'] for r in submitted_all} == counts, 'all-side profiles differ')
        comparison_hashes = {name:sha256((args.scratch/name).read_bytes()).hexdigest()
                             for name in ('diamond-profiles.json','diamond-all-profiles.json')}
    require(all(any(all(a<=b for a,b in zip(p,q)) for q in maximal) for p in counts), 'maxima fail to dominate')
    ee,core,witness,states = core_table(); certificates = []; deficits = []
    for p,q in product(maximal,repeat=2):
        value,a,b = min((cost+p[a]+q[b],a,b) for a in range(16) for b in range(16)
                       if (cost:=core[16*a+b]) < 99)
        require(value <= 0, 'profile pair fails fixed-pair reduction')
        packing,cover = witness[16*a+b]
        packing = list(packing); cover = list(cover); local = set(ee); next_vertex = 6
        for z,pp,k in ((0,p,a),(1,q,b)):
            n,s,ct,side,pw = examples[pp]
            mapping = {**{i:next_vertex+i for i in range(n)}, n:4,n+1:5}
            next_vertex += n
            local |= {(z,mapping[i]) for i in range(n)}
            local |= {tuple(sorted((mapping[i],mapping[j]))) for i,j in side}
            mm,qq = pw[k]
            packing += [(z,mapping[i],mapping[j]) for i,j in mm]
            cover += [tuple(sorted((mapping[i],mapping[j]))) for i,j in mm]
            cover += [tuple(sorted((z,mapping[i]))) for i in qq]
        check_pair(local,packing,cover); deficits.append(value)
        certificates.append({'profiles':[list(p),list(q)],'coordinates':[a,b],
                             'deficit':value,'packing':packing,'cover':cover,
                             'edges':sorted(local)})
    report = {'date':'2026-12-02','review':'independent agent-assisted exact check',
              'scope':'diamond common-neighbor core local spoke reduction; no full Tuza result',
              'by_order':by_order,'all_admissible_patterns':sum(counts.values()),
              'non_wke_patterns':sum(r['non_wke_patterns'] for r in by_order),
              'legacy_n2_to_n6_patterns':sum(legacy.values()),'distinct_profiles':len(counts),
              'legacy_distinct_profiles':len(legacy),'wke_positive_patterns':wke_positive,
              'maximal_profiles':[list(p) for p in maximal],'core_packing_states':states,
              'fixed_marked_pair':[0,1],'maximal_ordered_profile_pairs':len(certificates),
              'worst_best_deficit':max(deficits),'pair_certificates':certificates,
              'formal_verification':'None: no Lean or Rocq proof checked',
              'enumeration_coverage':'all labelled graphs at each n=0..6 independently checked against permutation orbits',
              'elapsed_seconds':round(time.monotonic()-start,3),
              'checker_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
              'optional_submitted_comparison_sha256':comparison_hashes}
    out = Path(__file__).with_name('diamond-independent-results.json')
    out.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='pair_certificates'},indent=2),flush=True)


if __name__ == '__main__':
    main()
