#!/usr/bin/env python3
"""Replay the paw profile producer and check compact positive certificates.

The producer's raw profile calculations are replayed, not independently
reimplemented in full. All frontier profile entries and all assembled pair
certificates are independently reconstructed by matching-first Python code.
"""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path
import platform
import subprocess
import tempfile
import time

from core_transfers import EE, core_table, contact_table, frontier
import exact_graph_checks as check
from matching_profile_check import side_profile

PACKAGE = Path(__file__).resolve().parent


def graph_input(geng):
    """Independently cover all labelled graphs; count admissible contact choices."""
    lines = []
    coverage = []
    for n in range(7):
        graphs, labelled = check.graph_classes(geng, n)
        accepted = with_contact = 0
        for record, ee in graphs:
            lines.append(f'{n} {record}')
            adj = [set() for _ in range(n)]
            for v, w in ee:
                adj[v].add(w)
                adj[w].add(v)
            pendant = [()] + [(v,) for v in range(n)] + list(combinations(range(n), 2))
            for a, b, dd in product(range(-1, n), range(-1, n), pendant):
                cc = tuple(v for v in (a, b) if v >= 0) + dd
                freq = Counter(cc)
                if any(len(adj[v]) + freq[v] > 4 for v in range(n)):
                    continue
                reached = set(cc)
                while True:
                    more = reached | set().union(*(adj[v] for v in reached))
                    if more == reached:
                        break
                    reached = more
                if len(reached) != n:
                    continue
                accepted += 1
                with_contact += int(a == b and a >= 0)
        coverage.append({'private_order': n, 'isomorphism_classes': len(graphs),
                         'labelled_degree_at_most_four': labelled,
                         'admissible_patterns': accepted,
                         'contact_triangle_patterns': with_contact})
    return '\n'.join(lines) + '\n', coverage


def produce(geng, cxx):
    source, coverage = graph_input(geng)
    with tempfile.TemporaryDirectory(prefix='paw-verification-') as temp:
        temp = Path(temp)
        executable = temp / 'enumerate-side-profiles'
        graph_file = temp / 'private-graphs.txt'
        graph_file.write_text(source)
        subprocess.run([cxx, '-std=c++17', '-O3', str(PACKAGE / 'enumerate_side_profiles.cpp'),
                        '-o', str(executable)], check=True, capture_output=True, text=True)
        produced = subprocess.run([str(executable), str(graph_file), 'contact'],
                                  check=True, capture_output=True, text=True)
    return json.loads(produced.stdout), coverage, produced.stderr.strip()


def make_certificates(rows, coverage):
    no = [i for i, row in enumerate(rows) if row['contact_profile'][0] == 99]
    yes = [i for i, row in enumerate(rows) if row['contact_profile'][0] != 99]
    aa = frontier(rows, no, ['profile'])
    bb = frontier(rows, yes, ['profile', 'contact_profile'])
    selected = aa + bb
    index = {old: new for new, old in enumerate(selected)}
    ordinary, states = core_table()
    contact = contact_table()
    pairs = [(i, j, False) for i, j in combinations_with_replacement(aa, 2)]
    pairs += [(i, j, True) for i, j in product(aa, bb)]
    templates, template_index, rules = [], {}, []
    for i, j, allowed in pairs:
        p, q = rows[i], rows[j]
        choices = [(c['cost'] + p['profile'][a] + q['profile'][b], False, a, b)
                   for (a, b), c in ordinary.items()]
        if allowed:
            choices += [(c['cost'] + p['profile'][a] + q['contact_profile'][b], True, a, b)
                        for (a, b), c in contact.items()]
        value, use, a, b = min(choices)
        check.require(value <= 0, 'frontier pair has no reduction')
        cc = (contact if use else ordinary)[a, b]
        key = (tuple(cc['packing']), tuple(cc['cover']))
        if key not in template_index:
            template_index[key] = len(templates)
            templates.append({'packing': cc['packing'], 'cover': cc['cover']})
        rules.append([index[i], index[j], int(use), a, b, template_index[key], value])
    counts = {'raw_side_patterns': sum(row['count'] for row in rows),
              'joint_profiles': len(rows),
              'no_contact_triangle_patterns': sum(rows[i]['count'] for i in no),
              'contact_triangle_patterns': sum(rows[i]['count'] for i in yes),
              'no_contact_frontier': len(aa), 'contact_joint_frontier': len(bb),
              'core_packing_edge_states': states, 'ordinary_core_boundary_states': len(ordinary),
              'contact_core_boundary_states': len(contact), 'pair_rules': len(rules),
              'rules_using_contact_triangle': sum(rule[2] for rule in rules),
              'core_templates': len(templates), 'worst_deficit': max(rule[-1] for rule in rules)}
    check.require(counts['raw_side_patterns'] == sum(r['admissible_patterns'] for r in coverage),
                  'producer and separate contact screen disagree')
    check.require(counts['contact_triangle_patterns'] == sum(r['contact_triangle_patterns'] for r in coverage),
                  'producer and separate contact-type screen disagree')
    # Independently check the domination needed to pass from all rows to frontiers.
    for indices, maximum, fields in ((no, aa, ['profile']), (yes, bb, ['profile', 'contact_profile'])):
        for i in indices:
            check.require(any(all(rows[i][field][k] <= rows[j][field][k]
                                  for field in fields for k in range(64)) for j in maximum),
                          'a raw profile is not dominated by its class frontier')
    frontiers = [{k: rows[i][k] for k in ('n', 'graph6', 'contacts', 'profile', 'contact_profile')}
                 for i in selected]
    data = {'schema': 'paw-local-reduction-v1', 'counts': counts, 'coverage': coverage,
            'frontier_rows': frontiers, 'core_templates': templates,
            'pair_rule_columns': ['side_0', 'side_1', 'use_contact_triangle_on_side_1',
                                  'boundary_0', 'boundary_1', 'core_template', 'deficit'],
            'pair_rules': rules}
    return json.loads(json.dumps(data))


def independently_check_certificates(data):
    rows = data['frontier_rows']
    witnesses = {}
    for i, row in enumerate(rows):
        pp, ww = side_profile(row)
        check.require(pp == row['profile'], 'matching-first ordinary frontier profile differs')
        witnesses[i, False] = ww
        if row['contact_profile'][0] != 99:
            n = row['n']
            v = next(v for v, t in row['contacts'] if t == 0)
            check.require([v, 1] in row['contacts'], 'contact triangle unavailable')
            pp, ww = side_profile(row, ((v, n), (v, n+1)), 0)
            check.require(pp == row['contact_profile'], 'matching-first contact frontier profile differs')
            witnesses[i, True] = ww
    sizes = Counter()
    for i, j, use, a, b, template, deficit in data['pair_rules']:
        cc = data['core_templates'][template]
        packing, cover = list(map(tuple, cc['packing'])), list(map(tuple, cc['cover']))
        edges, start = set(EE), 6
        for z, k, coordinate, contact in ((0, i, a, False), (1, j, b, bool(use))):
            row, n = rows[k], rows[k]['n']
            translate = {**{v: start+v for v in range(n)}, **{n+t: 3+t for t in range(3)}}
            side = check.g6_edges(row['graph6'], n) | frozenset((v, n+t) for v, t in row['contacts'])
            edges |= {tuple(sorted((translate[v], translate[w]))) for v, w in side}
            edges |= {(z, start+v) for v in range(n)}
            if contact:
                v = next(v for v, t in row['contacts'] if t == 0)
                packing.append((3, 4, start+v))
                cover.extend(((3, start+v), (4, start+v)))
            ww = witnesses[k, contact][coordinate]
            packing.extend((z, translate[v], translate[w]) for v, w in ww['M'])
            cover.extend(tuple(sorted((translate[v], translate[w]))) for v, w in ww['M'])
            cover.extend(tuple(sorted((z, translate[v]))) for v in ww['Q'])
            start += n
        check.check_pair(edges, packing, cover)
        check.require(len(cover)-2*len(packing) == deficit, 'certificate deficit differs')
        adj = [set() for _ in range(start)]
        for v, w in edges:
            adj[v].add(w)
            adj[w].add(v)
        check.require(max(map(len, adj)) <= 11, 'representative exceeds endpoint-degree model')
        check.require(max(len(adj[v] & adj[w]) for v, w in edges) <= 4,
                      'representative violates codegree four')
        sizes[len(packing), len(cover)] += 1
    return {'frontier_rows_recomputed_matching_first': len(rows),
            'assembled_pair_certificates_checked': len(data['pair_rules']),
            'packing_cover_sizes': {f'{a},{b}': n for (a, b), n in sorted(sizes.items())}}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--geng', type=Path, required=True)
    ap.add_argument('--cxx', default='c++')
    ap.add_argument('--regenerate-certificates', action='store_true')
    ap.add_argument('--report', type=Path)
    args = ap.parse_args()
    started = time.monotonic()
    rows, coverage, producer_summary = produce(args.geng.resolve(), args.cxx)
    data = make_certificates(rows, coverage)
    checked = independently_check_certificates(data)
    certificate_file = PACKAGE / 'certificates.json'
    if args.regenerate_certificates:
        certificate_file.write_text(json.dumps(data, separators=(',', ':')) + '\n')
    else:
        check.require(data == json.loads(certificate_file.read_text()),
                      'recomputed positive certificate package differs from committed file')
    sources = ['enumerate_side_profiles.cpp', 'verify_paw_reduction.py', 'core_transfers.py',
               'exact_graph_checks.py', 'matching_profile_check.py', 'certificates.json']
    report = {'date': '2026-12-02', 'status': 'producer replay and partial independent computational check passed',
              'claim': 'paw common-neighbor core, at most six private vertices in each endpoint core-containing link component: local edge reduction',
              'counts': data['counts'], 'coverage': coverage, 'checks': checked,
              'producer_summary': producer_summary, 'python': platform.python_version(),
              'compiler': subprocess.check_output([args.cxx, '--version'], text=True).splitlines()[0],
              'geng_binary_sha256': sha256(args.geng.read_bytes()).hexdigest(),
              'source_sha256': {name: sha256((PACKAGE/name).read_bytes()).hexdigest() for name in sources},
              'independent_scope': 'All labelled-graph coverage/contact counts, all 54 frontier profiles by matching-first search, and all 1470 assembled certificates; raw nonfrontier profile values are producer replay only.',
              'formal_verification': 'None: no Lean or Rocq proof checked',
              'elapsed_seconds': round(time.monotonic()-started, 3)}
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
