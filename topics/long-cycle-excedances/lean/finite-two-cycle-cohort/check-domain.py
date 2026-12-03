"""Verify every original two-cycle pair at lower sizes 192 through 250."""

from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import runpy
from shutil import copyfile
from time import perf_counter

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
WIDE = runpy.run_path(str(LEAN / 'fourier-wide-interlacing/check.py'))
BASE = WIDE['BASE']
COMMON = runpy.run_path(str(LEAN / 'common-pin/check.py'))
AUDIT = runpy.run_path(str(LEAN / 'compact-rows/check.py'))['audit_module']
GENERATE = runpy.run_path(str(HERE / 'generate.py'))
DIRS = (HERE, LEAN / 'finite-two-cycle-prefix', LEAN / 'finite-halfaxis',
        LEAN / 'finite-halfaxis-block', LEAN / 'compact-rows', LEAN / 'two-cycle-determinant',
        *BASE['SOURCE_DIRS'], *(p for p in sorted(LEAN.glob('fourier-*')) if p.is_dir()))
CHECKED = {'FiniteTwoCycleWindows', 'FiniteTwoCycleCertificate', 'FiniteTwoCyclePrefixRows'}
STEM = 'FiniteTwoCycleDomain'
LANES = 4


def ranges():
    return [(k, max(192, 2*k), min(250, 3*k-2)) for k in range(65,126)]


def join_source(domain):
    imports = '\n'.join(f'import {STEM}ProofK{k}' for k,_,_ in domain)
    cases = '\n'.join(
        f'  · exact {STEM}Cutoff{k}.original_pairs (n:=n) (by omega) (by omega)'
        for k,_,_ in domain)
    return f'''{imports}
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite

theorem original_interlacing_two_cycle_through250 {{n k : ℕ}}
    (hn : 192 ≤ n) (hN : n ≤ 250) (hlo : 2*k ≤ n) (hhi : n+1 < 3*k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  have hk : 65 ≤ k := by omega
  have hK : k ≤ 125 := by omega
  interval_cases k
{cases}

#print axioms original_interlacing_two_cycle_through250
end RepositoryQuotientAudit
'''


def plan():
    ordered = {}
    frozen = set()
    for root in ('FiniteTwoCycleCertificate', 'FiniteTwoCyclePrefixRows'):
        sources, pinned = BASE['plan'](root, {root}, DIRS)
        ordered.update(sources)
        frozen.update(pinned)
    WIDE['apply_fourier_ports'](ordered)
    return ordered, frozen


def lane_ranges():
    lanes = [[] for _ in range(LANES)]
    costs = [0] * LANES
    weighted = []
    for k, first, last in ranges():
        windows = sum(4 if n <= 204 else 5 for n in range(first, last+1))
        weighted.append((2 * windows + 90, k, first, last))
    for cost, k, first, last in sorted(weighted, reverse=True):
        lane = min(range(LANES), key=costs.__getitem__)
        costs[lane] += cost
        lanes[lane].append((k, first, last))
    return tuple(tuple(sorted(lane)) for lane in lanes)


def staged_sources(domain):
    for k, first, last in domain:
        yield f'{STEM}DataK{k}', GENERATE['group_numeric'](k, first, last, stem=STEM), set()
        yield f'{STEM}ProofK{k}', GENERATE['group_proof'](k, first, last, stem=STEM), {'original_pairs'}


def prepare(project, retained):
    ordered, frozen = plan()
    BASE['start'](project, retained, COMMON)
    BASE['compile_closure'](project, ordered, frozen, new=CHECKED, strict=True,
        final='RepositoryQuotientAudit.original_two_cycle_interlacing_of_checked_windows')
    return project / '.lake/build/lib/lean'


def lane_directory(evidence, lane):
    return evidence / f'finite-two-cycle-objects-{lane}'


def lane_check(project, retained, evidence, lane):
    started = perf_counter()
    destination = lane_directory(evidence, lane)
    destination.mkdir(parents=True)
    objects = prepare(project, retained)
    domain = lane_ranges()[lane]
    manifest = {}
    for name, source, axioms in staged_sources(domain):
        before = perf_counter()
        data = source.encode('utf-8')
        (project / f'{name}.lean').write_bytes(data)
        AUDIT(project, name, axioms)
        obj = objects / f'{name}.olean'
        copyfile(obj, destination / obj.name)
        manifest[name] = {'source': sha256(data).hexdigest(), 'object': sha256(obj.read_bytes()).hexdigest()}
        print(f'Checked {name} in {perf_counter()-before:.3f} wall seconds', flush=True)
    (destination / 'manifest.json').write_text(json.dumps(manifest, sort_keys=True, indent=2)+'\n')
    print(f'PASS lane {lane}: {sum(last+1-first for _,first,last in domain)} original adjacent pairs, '
          f'{perf_counter()-started:.3f} wall seconds', flush=True)


def join(project, retained, evidence):
    objects = prepare(project, retained)
    for lane, domain in enumerate(lane_ranges()):
        directory = lane_directory(evidence, lane)
        manifest = json.loads((directory / 'manifest.json').read_text())
        expected = {name: sha256(source.encode('utf-8')).hexdigest()
                    for name, source, _ in staged_sources(domain)}
        if set(manifest) != set(expected):
            raise ValueError(f'Unexpected module set in lane {lane}')
        for name, source in expected.items():
            obj = directory / f'{name}.olean'
            if manifest[name] != {'source': source, 'object': sha256(obj.read_bytes()).hexdigest()}:
                raise ValueError(f'Source or object hash mismatch for {name}')
            copyfile(obj, objects / obj.name)
            print(f'Loaded checked lane {lane} input {name}: {manifest[name]}', flush=True)
    name = 'FiniteTwoCycleRange'
    (project / f'{name}.lean').write_text(join_source(ranges()))
    AUDIT(project, name, {'original_interlacing_two_cycle_through250'})
    print(f'PASS: {sum(last+1-first for _,first,last in ranges())} original adjacent pairs', flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('project', type=Path, nargs='?')
    parser.add_argument('--retained-imports', type=Path)
    parser.add_argument('--evidence', type=Path)
    parser.add_argument('--lane', type=int, choices=range(LANES))
    parser.add_argument('--plan', action='store_true')
    args = parser.parse_args()
    if args.plan:
        ordered, frozen = plan()
        print(f'{len(ordered)} common modules and {len(frozen)} frozen imports')
        for lane, domain in enumerate(lane_ranges()):
            pairs = sum(last+1-first for _,first,last in domain)
            print(f'Lane {lane}: {len(domain)} cutoffs, {pairs} pairs')
        domain = ranges()
        print(f'{sum(last+1-first for _,first,last in domain)} pairs, {2*len(domain)+1} generated modules')
    elif args.project is None or args.evidence is None:
        parser.error('a fresh project directory and an evidence directory are required')
    else:
        archive = args.retained_imports.resolve(strict=True) if args.retained_imports is not None else None
        if args.lane is None:
            join(args.project.resolve(), archive, args.evidence.resolve())
        else:
            lane_check(args.project.resolve(), archive, args.evidence.resolve(), args.lane)
