#!/usr/bin/env python3
"""Independent exhaustive check of the octahedral-link local reduction.

No imports from the submitted computation.  Matching-first WKE recognition
differs from its Q-first search.  All 2**15 labelled six-vertex graphs are
checked against the generated isomorphism classes, so this small-order
coverage check does not assume geng's correctness.  Standard library only.
"""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from pathlib import Path
import platform
import subprocess
import time


PAIRS = tuple(combinations(range(6), 2))
PAIR_INDEX = {e: i for i, e in enumerate(PAIRS)}
PERMS = tuple(permutations(range(6)))
C_EDGES = {(0, 2), (0, 3), (1, 2), (1, 3)}
C_PERMS = tuple(p for p in permutations(range(4))
                if {tuple(sorted((p[a], p[b]))) for a, b in C_EDGES} == C_EDGES)


def need(condition, message):
    if not condition:
        raise ValueError(message)


def read_g6(s):
    a = [ord(c) - 63 for c in s]
    need(len(a) == 4 and a[0] == 6 and all(0 <= c < 64 for c in a),
         'expected order-six graph6')
    ee = set()
    k = 0
    for v in range(1, 6):
        for u in range(v):
            if a[1 + k // 6] & (1 << (5 - k % 6)):
                ee.add((u, v))
            k += 1
    return frozenset(ee)


def edge_mask(ee):
    return sum(1 << PAIR_INDEX[e] for e in ee)


def renamed(ee, p):
    return frozenset(tuple(sorted((p[a], p[b]))) for a, b in ee)


def adjacency(n, ee):
    adj = [set() for _ in range(n)]
    for u, v in ee:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def matchings(adj, available=None):
    if available is None:
        available = frozenset(range(len(adj)))
    if not available:
        yield ()
        return
    v = min(available)
    other = available - {v}
    for u in sorted(adj[v] & other):
        for rest in matchings(adj, other - {u}):
            yield ((v, u),) + rest
    yield from matchings(adj, other)


def components(adj):
    unused = set(range(len(adj)))
    result = []
    while unused:
        reached = {min(unused)}
        while True:
            nxt = reached | set().union(*(adj[v] for v in reached))
            if nxt == reached:
                break
            reached = nxt
        result.append(reached)
        unused -= reached
    return result


def link_edges(ee, contacts):
    return (frozenset((0, c) for c in range(1, 5)) |
            frozenset((a + 1, b + 1) for a, b in C_EDGES) |
            frozenset((a + 5, b + 5) for a, b in ee) |
            frozenset((c + 1, b + 5) for c, b in enumerate(contacts) if b >= 0))


def matching_first_wke(ee):
    """Enumerate every M; Q is a vertex cover of H-M of size <= |M|."""
    ee = tuple(sorted(ee))
    idx = {e: i for i, e in enumerate(ee)}
    adj = adjacency(11, ee)
    inc = [0] * 11
    for i, (u, v) in enumerate(ee):
        inc[u] |= 1 << i
        inc[v] |= 1 << i

    @lru_cache(None)
    def cover(mask, budget):
        if not mask:
            return ()
        if not budget:
            return None
        # Edges with disjoint endpoints give a valid cover lower bound.
        occupied = set()
        lower = 0
        for i, (u, v) in enumerate(ee):
            if mask >> i & 1 and u not in occupied and v not in occupied:
                occupied.update((u, v))
                lower += 1
        if lower > budget:
            return None
        i = (mask & -mask).bit_length() - 1
        for v in sorted(ee[i], key=lambda x: -(inc[x] & mask).bit_count()):
            q = cover(mask & ~inc[v], budget - 1)
            if q is not None:
                return (v,) + q
        return None

    full = (1 << len(ee)) - 1
    for mm in matchings(adj):
        removed = sum(1 << idx[e] for e in mm)
        qq = cover(full ^ removed, len(mm))
        if qq is not None:
            need(len(qq) == len(set(qq)) <= len(mm), 'bad WKE sizes')
            need(len({v for e in mm for v in e}) == 2 * len(mm), 'bad matching')
            need(all(a in qq or b in qq or (a, b) in mm for a, b in ee),
                 'bad WKE edge condition')
            return {'M': mm, 'Q': qq}
    return None


def graph_edges(ee, contacts):
    core = {(0, v) for v in range(1, 7)}
    core |= {(a, c) for a in (1, 2) for c in range(3, 7)}
    core |= {(a + 3, b + 3) for a, b in C_EDGES}
    return (core | {(1, b + 7) for b in range(6)} |
            {(a + 7, b + 7) for a, b in ee} |
            {(c + 3, b + 7) for c, b in enumerate(contacts) if b >= 0})


def check_certificate(ee, packing, cover, centers=(0, 1)):
    xx = {tuple(sorted(e)) for e in cover}
    need(len(xx) == len(cover) and xx <= ee, 'bad cover edge list')
    need(len(xx) <= 2 * len(packing), 'positive reduction deficit')
    spent = set()
    for t in packing:
        need(len(t) == len(set(t)) == 3, 'bad triangle vertices')
        te = set(combinations(sorted(t), 2))
        need(te <= ee and not te & spent, 'nontriangle or overlapping packing')
        spent |= te
    need(all(set(e) & set(centers) or e in xx for e in spent), 'uncovered spent edge')
    # Enumerate all center triangles from their full neighborhoods.
    for z in centers:
        nn = {b if a == z else a for a, b in ee if z in (a, b)}
        for a, b in combinations(sorted(nn), 2):
            if (a, b) in ee:
                need(bool({tuple(sorted((z, a))), tuple(sorted((z, b))), (a, b)} & xx),
                     'uncovered marked triangle')


def direct_certificate(ee, contacts, mm, omitted):
    packing = [(0, 3, 5), (0, 4, 6), (1, 3, 6), (1, 4, 5)]
    packing += [(1, 7 + a, 7 + b) for a, b in mm]
    cover = {(a + 3, b + 3) for a, b in C_EDGES} | {(0, 1), (0, 2)}
    cover |= {(7 + a, 7 + b) for a, b in mm}
    cover |= {(1, b + 7) for b in range(6) if b not in omitted}
    check_certificate(graph_edges(ee, contacts), packing, cover)


def canonical(contacts, autos):
    best = None
    witness = None
    for p in autos:
        for q in C_PERMS:
            c = tuple(p[contacts[q[i]]] if contacts[q[i]] >= 0 else -1 for i in range(4))
            if best is None or c < best:
                best, witness = c, (p, q)
    return best, witness


def transported_certificate(packing, cover, witness):
    p, q = witness
    inv = {p[j]: j for j in range(6)}
    vertex = {0: 0, 1: 1, 2: 2,
              **{3 + j: 3 + q[j] for j in range(4)},
              **{7 + j: 7 + inv[j] for j in range(6)}}
    return ([tuple(vertex[v] for v in t) for t in packing],
            [tuple(vertex[v] for v in e) for e in cover])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--geng', type=Path, required=True)
    ap.add_argument('--topic', type=Path, default=Path(__file__).resolve().parents[1])
    ap.add_argument('--output', type=Path)
    args = ap.parse_args()
    start = time.monotonic()
    topic = args.topic.resolve()
    screen = json.loads((topic / 'results/octahedral-private-screen.json').read_text())
    submitted_orbits = json.loads((topic / 'results/octahedral-private-orbits.json').read_text())
    certs = json.loads((topic / 'results/octahedral-pair-search.json').read_text())['results']
    records = subprocess.run([str(args.geng), '-q', '-D4', '6'],
                             capture_output=True, text=True, check=True).stdout.splitlines()
    need(len(records) == len(set(records)), 'duplicate generator rows')
    graphs = {s: read_g6(s) for s in records}

    # Independent complete labelled universe and disjoint generator orbits.
    bounded_masks = {m for m in range(1 << 15)
                     if max(sum(bool(m >> i & 1) for i, e in enumerate(PAIRS) if v in e)
                            for v in range(6)) <= 4}
    covered = set()
    automorphisms = {}
    for g, ee in graphs.items():
        own = edge_mask(ee)
        images = [edge_mask(renamed(ee, p)) for p in PERMS]
        orbit = set(images)
        need(not covered & orbit, 'isomorphic duplicate generator rows')
        need(orbit <= bounded_masks, 'generator violates degree bound')
        covered |= orbit
        automorphisms[g] = [p for p, image in zip(PERMS, images) if image == own]
    need(covered == bounded_masks, 'generator misses a labelled six-vertex graph')
    print(json.dumps({'six_vertex_classes': len(graphs), 'labelled_degree_le4': len(covered)}), flush=True)

    counts = Counter()
    residual = set()
    orbit_groups = defaultdict(list)
    matching_hist = Counter()
    wke_cache = {}
    wke_witnesses = {}
    wke_certificates = {}
    for g, ee in graphs.items():
        adj = adjacency(6, ee)
        mm = tuple(matchings(adj))
        nu = max(map(len, mm))
        matching_hist[nu] += 1
        cc = components(adj)
        autos = automorphisms[g]
        for contacts in product(range(-1, 6), repeat=4):
            freq = Counter(b for b in contacts if b >= 0)
            if any(len(adj[b]) + freq[b] > 4 for b in range(6)):
                continue
            if any(not component & freq.keys() for component in cc):
                continue
            counts['all_connected_link_patterns'] += 1
            noncontact = set(range(6)) - freq.keys()
            if nu == 3:
                direct_certificate(ee, contacts, next(m for m in mm if len(m) == 3),
                                   {min(noncontact)})
                counts['perfect_matching'] += 1
                continue
            counts['connected_link_patterns'] += 1
            unmatched_pair = next((m for m in mm if len(m) == 2 and
                                   set(range(6)) - {v for e in m for v in e} <= noncontact), None)
            if unmatched_pair is not None:
                omitted = set(range(6)) - {v for e in unmatched_pair for v in e}
                direct_certificate(ee, contacts, unmatched_pair, omitted)
                counts['two_unmatched_noncontacts'] += 1
                continue
            key, witness = canonical(contacts, autos)
            if (g, key) not in wke_cache:
                w = matching_first_wke(link_edges(ee, key))
                wke_cache[g, key] = w is not None
                if w is not None:
                    wke_witnesses[g, key] = w
                    # WKE => explicit singleton-u reduction, independently checked.
                    translate = {0: 0, **{i + 1: i + 3 for i in range(4)},
                                 **{i + 5: i + 7 for i in range(6)}}
                    packing = [(1, translate[a], translate[b]) for a, b in w['M']]
                    cover = [(translate[a], translate[b]) for a, b in w['M']]
                    cover += [(1, translate[q]) for q in w['Q']]
                    check_certificate(graph_edges(ee, key), packing, cover, centers=(1,))
                    wke_certificates[g, key] = (packing, cover)
            if wke_cache[g, key]:
                counts['wke_neighbor_link'] += 1
                packing, cover = transported_certificate(*wke_certificates[g, key], witness)
                check_certificate(graph_edges(ee, contacts), packing, cover, centers=(1,))
            else:
                counts['residual'] += 1
                residual.add((g, contacts))
                orbit_groups[g, key].append((contacts, witness))
        print(json.dumps({'graph6': g, 'nu': nu, 'cumulative': dict(counts)}), flush=True)

    expected_counts = {k: counts[k] for k in screen['counts']}
    need(expected_counts == screen['counts'], 'submitted screen counts differ')
    submitted_residual = {(r['private_graph6'], tuple(r['contacts'])) for r in screen['residual']}
    need(len(submitted_residual) == len(screen['residual']) and residual == submitted_residual,
         'submitted residual rows differ')
    for r in screen['residual']:
        need(frozenset(map(tuple, r['private_edges'])) == graphs[r['private_graph6']],
             'bad residual private edges')
        need(r['private_matching_number'] == max(map(len, matchings(adjacency(6, graphs[r['private_graph6']])))),
             'bad residual matching number')
    orbit_rows = submitted_orbits['orbits']
    submitted_keys = {(r['private_graph6'], tuple(r['contacts'])) for r in orbit_rows}
    need(len(submitted_keys) == len(orbit_rows) == submitted_orbits['residual_orbits'] and
         submitted_keys == set(orbit_groups), 'orbit keys differ')
    need(submitted_orbits['residual_labeled_patterns'] == len(residual), 'orbit total differs')
    for r in orbit_rows:
        key = (r['private_graph6'], tuple(r['contacts']))
        need(r['multiplicity'] == len(orbit_groups[key]), 'orbit multiplicity differs')
        need(frozenset(map(tuple, r['private_edges'])) == graphs[key[0]], 'bad orbit private edges')

    cert_keys = {(r['private_graph6'], tuple(r['contacts'])) for r in certs}
    need(len(cert_keys) == len(certs) and cert_keys == submitted_keys, 'certificate coverage differs')
    sizes = Counter()
    transported = 0
    for i, cert in enumerate(certs):
        need(cert['orbit'] == i, 'unexpected orbit index')
        need(not cert.get('not_found'), 'missing certificate')
        key = (cert['private_graph6'], tuple(cert['contacts']))
        expected_row = orbit_rows[i]
        need(key == (expected_row['private_graph6'], tuple(expected_row['contacts'])),
             'certificate order differs')
        local = graph_edges(graphs[key[0]], key[1])
        need(len(cert['edges']) == len(local) and set(map(tuple, cert['edges'])) == local,
             'certificate stored graph differs from independent reconstruction')
        check_certificate(local, cert['packing'], cert['cover'])
        sizes[len(cert['packing']), len(cert['cover'])] += 1
        for raw, witness in orbit_groups[key]:
            packing, cover = transported_certificate(cert['packing'], cert['cover'], witness)
            check_certificate(graph_edges(graphs[key[0]], raw), packing, cover)
            transported += 1
    need(transported == len(residual), 'not all residual certificates transported')
    inputs = ['code/octahedral_private.py', 'code/octahedral_orbits.py',
              'code/octahedral_certificates.py', 'results/octahedral-private-screen.json',
              'results/octahedral-private-orbits.json', 'results/octahedral-pair-search.json']
    report = {
        'review': 'agent-assisted independent exact reconstruction and certificate replay',
        'date': '2026-12-02',
        'claim': 'Under maximum edge triangle-codegree <=4, an octahedral degree-six vertex adjacent to a degree-eleven vertex with connected link gives a reducible singleton or pair.',
        'scope': 'local lemma only; neither all maximum-degree-eleven graphs nor full Tuza conjecture',
        'python': platform.python_version(),
        'generator': str(args.geng), 'generator_options': '-q -D4 6',
        'generator_completeness': 'independently checked against all 2^15 labelled graphs; no unverified isomorphism-enumeration completeness assumption remains at order six',
        'labelled_graph_universe': 1 << 15, 'labelled_max_degree_four': len(covered),
        'six_vertex_classes': len(graphs),
        'class_private_matching_histogram': dict(sorted(matching_hist.items())),
        'counts': dict(counts), 'wke_orbits_independently_decided': len(wke_cache),
        'wke_positive_orbits': len(wke_witnesses),
        'wke_singleton_certificates_transported_and_checked': counts['wke_neighbor_link'],
        'residual_private_graph_types': len({g for g, c in residual}),
        'residual_orbits': len(orbit_groups),
        'pair_certificates_checked': len(certs), 'transported_certificates_checked': transported,
        'total_admissible_patterns_with_explicit_reduction_replayed': counts['all_connected_link_patterns'],
        'pair_packing_cover_sizes': {f'{a},{b}': n for (a, b), n in sorted(sizes.items())},
        'formal_verification': 'None: no Lean or Rocq proof is claimed or checked',
        'elapsed_seconds': round(time.monotonic() - start, 3),
        'input_sha256': {name: sha256((topic / name).read_bytes()).hexdigest() for name in inputs},
        'checker_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'geng_binary_sha256': sha256(args.geng.read_bytes()).hexdigest(),
    }
    output = args.output or topic / 'review/octahedral-independent-results.json'
    output.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2), flush=True)


if __name__ == '__main__':
    main()
