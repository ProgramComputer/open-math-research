#!/usr/bin/env python3
"""Fresh paw audit: full matching-first enumeration and positive replay.

Imports no producer or other review module. Python standard library only;
the companion independently written C++17 program computes all raw profiles.
"""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from pathlib import Path
import subprocess
import tempfile
import time

REVIEW = Path(__file__).resolve().parent
PACKAGE = REVIEW.parent/'paw'
CORE = frozenset({(0,1), (2,3), (2,4), (3,4), (2,5)} |
                 {(z,c) for z in (0,1) for c in range(2,6)})


def decode(record):
    data = [ord(c)-63 for c in record]
    assert data and all(0 <= x <= 63 for x in data)
    n = data[0]
    assert n <= 6 and len(data) == 1+(n*(n-1)//2+5)//6
    pairs = list(combinations(range(n),2))
    pairs.sort(key=lambda e:(e[1],e[0]))
    return n, frozenset(e for i,e in enumerate(pairs)
                        if data[1+i//6] & (1<<(5-i%6)))


def labelled_coverage(geng):
    lines, coverage = [], []
    for n in range(7):
        records = ['?'] if n == 0 else subprocess.check_output(
            [str(geng),'-q','-D4',str(n)],text=True).splitlines()
        pairs = list(combinations(range(n),2))
        index = {e:i for i,e in enumerate(pairs)}
        universe = set()
        for mask in range(1<<len(pairs)):
            degree = [0]*n
            for i,(a,b) in enumerate(pairs):
                if mask&(1<<i):
                    degree[a] += 1
                    degree[b] += 1
            if all(d <= 4 for d in degree):
                universe.add(mask)
        seen = set()
        for record in records:
            order, edges = decode(record)
            assert order == n
            orbit = {sum(1<<index[tuple(sorted((p[a],p[b])))] for a,b in edges)
                     for p in permutations(range(n))}
            assert orbit <= universe and not orbit & seen
            seen |= orbit
            lines.append(f'{n} {record}')
        assert seen == universe
        coverage.append({'private_order':n,'classes':len(records),'labelled_graphs':len(seen)})
    return '\n'.join(lines)+'\n', coverage


def independent_raw_profiles(geng,cxx):
    source, coverage = labelled_coverage(geng)
    with tempfile.TemporaryDirectory(prefix='paw-independent-') as tmp:
        tmp = Path(tmp)
        (tmp/'graphs.txt').write_text(source)
        subprocess.run([cxx,'-std=c++17','-O3',str(REVIEW/'paw-matching-enumerator.cpp'),
                        '-o',str(tmp/'enumerate')],check=True,capture_output=True,text=True)
        process = subprocess.run([str(tmp/'enumerate'),str(tmp/'graphs.txt')],
                                 check=True,capture_output=True,text=True)
    profiles = {}
    for line in process.stdout.splitlines():
        row = list(map(int,line.split()))
        assert len(row) == 129 and row[0] > 0
        key = tuple(row[1:])
        assert key not in profiles
        profiles[key] = row[0]
    counts = [list(map(int,line.split())) for line in process.stderr.splitlines()]
    assert [r[0] for r in counts] == list(range(7))
    for row, (n, admitted, contact) in zip(coverage,counts):
        assert row['private_order'] == n
        row.update(admissible_patterns=admitted,contact_patterns=contact)
    return profiles,coverage,sha256(process.stdout.encode()).hexdigest()


def side_edges(row):
    n, internal = decode(row['graph6'])
    assert n == row['n']
    contacts = [tuple(e) for e in row['contacts']]
    assert len(set(contacts)) == len(contacts)
    assert all(0 <= v < n and 0 <= tip < 3 for v,tip in contacts)
    assert all(sum(t == tip for _,t in contacts) <= limit
               for tip,limit in enumerate((1,1,2)))
    edges = internal | {(v,n+tip) for v,tip in contacts}
    assert all(sum(v in e for e in edges) <= 4 for v in range(n))
    reached = {v for v,_ in contacts}
    while True:
        more = reached | {w for e in internal if set(e)&reached for w in e}
        if more == reached:
            break
        reached = more
    assert reached == set(range(n))
    return n,frozenset(edges)


def python_profile(row,remove_contact):
    n, edges = side_edges(row)
    contact = None
    if remove_contact:
        candidates = [v for v in range(n) if (v,n) in edges and (v,n+1) in edges]
        assert len(candidates) == 1
        contact = candidates[0]
        edges -= {(contact,n),(contact,n+1)}
    ee = sorted(edges)
    incident = [0]*(n+3)
    for i,(a,b) in enumerate(ee):
        incident[a] |= 1<<i
        incident[b] |= 1<<i

    @lru_cache(None)
    def private_cover(mask):
        if not mask:
            return ()
        edge = ee[(mask&-mask).bit_length()-1]
        options = []
        for v in edge:
            if v < n:
                rest = private_cover(mask&~incident[v])
                if rest is not None:
                    options.append((v,)+rest)
        return min(options,key=lambda q:(len(q),q)) if options else None

    best = [99]*64
    witnesses = [None]*64
    def visit(available, matching, mask, tips):
        if not available:
            for covered in range(8):
                remaining = ((1<<len(ee))-1)&~mask
                for tip in range(3):
                    if covered&(1<<tip):
                        remaining &= ~incident[n+tip]
                q = private_cover(remaining)
                if q is None:
                    continue
                cost = len(q)-len(matching)
                for spent in range(8):
                    coordinate = 8*spent+covered
                    if not spent&tips and cost < best[coordinate]:
                        best[coordinate] = cost
                        witnesses[coordinate] = (tuple(matching),q,contact)
            return
        v = min(available)
        rest = available-{v}
        visit(rest,matching,mask,tips)
        for i,(a,b) in enumerate(ee):
            if v not in (a,b):
                continue
            w = b if v == a else a
            if w in rest:
                occupied = sum(1<<(x-n) for x in (v,w) if x >= n)
                visit(rest-{w},matching+[(a,b)],mask|(1<<i),tips|occupied)
    visit(set(range(n+3)),[],0,0)
    assert all(w is not None for w in witnesses)
    return best,witnesses


def reconstruct_rule(data,rule,witnesses):
    i,j,use,a,b,template,deficit = rule
    cc = data['core_templates'][template]
    packing = [tuple(t) for t in cc['packing']]
    cover = [tuple(sorted(e)) for e in cc['cover']]
    core_used = {e for t in packing for e in combinations(sorted(t),2)}
    for z,coordinate in ((0,a),(1,b)):
        spent = sum(1<<tip for tip in range(3) if (z,3+tip) in core_used)
        covered = sum(1<<tip for tip in range(3) if (z,3+tip) in cover)
        assert coordinate == 8*spent+covered
    if use:
        assert (3,4) in cover and (3,4) not in core_used
    edges = set(CORE)
    start = 6
    for z,k,coordinate,contact in ((0,i,a,False),(1,j,b,bool(use))):
        row = data['frontier_rows'][k]
        n, raw = side_edges(row)
        translate = {v:start+v for v in range(n)} | {n+t:3+t for t in range(3)}
        edges |= {tuple(sorted((translate[v],translate[w]))) for v,w in raw}
        edges |= {(z,start+v) for v in range(n)}
        mm,qq,contact_vertex = witnesses[k,contact][coordinate]
        if contact:
            p = start+contact_vertex
            packing.append((3,4,p))
            cover.extend(((3,p),(4,p)))
        packing.extend((z,translate[v],translate[w]) for v,w in mm)
        cover.extend(tuple(sorted((translate[v],translate[w]))) for v,w in mm)
        cover.extend((z,translate[v]) for v in qq)
        start += n
    assert len(set(cover)) == len(cover) and set(cover) <= edges
    assert len(cover)-2*len(packing) == deficit <= 0
    used = set()
    for triangle in packing:
        assert len(set(triangle)) == 3
        triangle_edges = set(combinations(sorted(triangle),2))
        assert triangle_edges <= edges and not triangle_edges&used
        used |= triangle_edges
    assert all(set(e)&{0,1} or e in cover for e in used)
    adj = [set() for _ in range(start)]
    for v,w in edges:
        adj[v].add(w)
        adj[w].add(v)
    for z in (0,1):
        for v,w in combinations(sorted(adj[z]),2):
            if w in adj[v]:
                assert set(combinations(sorted((z,v,w)),2))&set(cover)
    assert max(len(adj[v]&adj[w]) for v,w in edges) <= 4
    return len(packing),len(cover)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--geng',type=Path,required=True)
    parser.add_argument('--cxx',default='c++')
    parser.add_argument('--report',type=Path,default=REVIEW/'paw-independent-results.json')
    args = parser.parse_args()
    started = time.monotonic()
    profiles,coverage,digest = independent_raw_profiles(args.geng,args.cxx)
    data = json.loads((PACKAGE/'certificates.json').read_text())
    rows = data['frontier_rows']
    no = [i for i,r in enumerate(rows) if all(v == 99 for v in r['contact_profile'])]
    yes = [i for i in range(len(rows)) if i not in no]
    witnesses = {}
    for i,row in enumerate(rows):
        pp,ww = python_profile(row,False)
        assert pp == row['profile']
        witnesses[i,False] = ww
        if i in yes:
            pp,ww = python_profile(row,True)
            assert pp == row['contact_profile']
            witnesses[i,True] = ww
        assert tuple(row['profile']+row['contact_profile']) in profiles
    frontier_vectors = {i:tuple(r['profile']+r['contact_profile']) for i,r in enumerate(rows)}
    patterns = Counter()
    for vector,count in profiles.items():
        contact = not all(v == 99 for v in vector[64:])
        ids,width = (yes,128) if contact else (no,64)
        assert any(all(vector[k] <= frontier_vectors[j][k] for k in range(width)) for j in ids)
        patterns['contact' if contact else 'ordinary'] += count
    expected_pairs = set(combinations_with_replacement(no,2)) | set(product(no,yes))
    found_pairs = set()
    sizes = Counter()
    for rule in data['pair_rules']:
        i,j,use,*_ = rule
        assert (i,j) in expected_pairs and (i,j) not in found_pairs
        assert not use or (i in no and j in yes)
        found_pairs.add((i,j))
        sizes[reconstruct_rule(data,rule,witnesses)] += 1
    assert found_pairs == expected_pairs
    assert len(profiles) == data['counts']['joint_profiles'] == 8207
    assert sum(patterns.values()) == data['counts']['raw_side_patterns'] == 63873
    assert patterns['contact'] == data['counts']['contact_triangle_patterns'] == 5421
    assert patterns['ordinary'] == data['counts']['no_contact_triangle_patterns'] == 58452
    assert (len(no),len(yes),len(found_pairs)) == (49,5,1470)
    report = {'date':'2026-12-02','status':'Independent complete raw-profile and certificate check passed',
              'method':'Fresh matching-first C++ raw enumeration, fresh Python frontier witnesses and direct pair replay; no producer imports',
              'labelled_graph_coverage':coverage,'raw_patterns':sum(patterns.values()),
              'independently_recomputed_joint_profiles':len(profiles),
              'all_raw_profiles_dominated':True,'frontier_profiles_recomputed_in_python':len(rows),
              'pair_certificates_checked':len(found_pairs),
              'contact_triangle_rules':sum(rule[2] for rule in data['pair_rules']),
              'packing_cover_sizes':{str(k):v for k,v in sorted(sizes.items())},
              'raw_profile_histogram_sha256':digest,
              'source_sha256':{p.name:sha256(p.read_bytes()).hexdigest() for p in
                               (Path(__file__),REVIEW/'paw-matching-enumerator.cpp',PACKAGE/'certificates.json')},
              'formal_verification':'None: no Lean or Rocq theorem checked',
              'scope':'Finite side profiles and positive certificates checked exactly. Ambient extension and profile-domination implication reviewed on paper.',
              'elapsed_seconds':round(time.monotonic()-started,3)}
    args.report.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


if __name__ == '__main__':
    main()
