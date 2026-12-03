"""Verify original two-cycle pairs in a bounded lower-size range."""

from argparse import ArgumentParser
from dataclasses import dataclass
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
DIRS = (HERE, LEAN / 'finite-two-cycle-prefix', LEAN / 'finite-two-cycle-lower', LEAN / 'finite-halfaxis',
        LEAN / 'finite-halfaxis-block', LEAN / 'compact-rows', LEAN / 'two-cycle-determinant',
        *BASE['SOURCE_DIRS'], *(p for p in sorted(LEAN.glob('fourier-*')) if p.is_dir()))
CHECKED = {'FiniteTwoCycleWindows', 'FiniteTwoCycleCertificate', 'FiniteTwoCyclePrefixRows'}


@dataclass(frozen=True)
class SizeRange:
    first: int
    last: int
    stem: str
    joined_module: str
    endpoint: str
    certificate_module: str
    certificate_theorem: str
    lanes: int

    def cutoff_bounds(self):
        return (self.first+1)//3+1, self.last//2


UPPER = SizeRange(192, 250, 'FiniteTwoCycleDomain', 'FiniteTwoCycleRange',
    'original_interlacing_two_cycle_through250', 'FiniteTwoCycleCertificate',
    'original_two_cycle_interlacing_of_checked_windows', 4)
LOWER = SizeRange(144, 191, 'LowerTwoCycleDomain', 'LowerTwoCycleRange',
    'original_interlacing_two_cycle_144_through191', 'LowerSizeTwoCycleCertificate',
    'original_lower_size_two_cycle_interlacing_of_checked_windows', 3)


def ranges(size_range):
    lo, hi = size_range.cutoff_bounds()
    return [(k, max(size_range.first, 2*k), min(size_range.last, 3*k-2))
            for k in range(lo, hi+1)]


def join_source(size_range):
    domain = ranges(size_range)
    k_min, k_max = size_range.cutoff_bounds()
    imports = '\n'.join(f'import {size_range.stem}ProofK{k}' for k,_,_ in domain)
    cases = '\n'.join(
        f'  · exact {size_range.stem}Cutoff{k}.original_pairs (n:=n) (by omega) (by omega)'
        for k,_,_ in domain)
    return f'''{imports}
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite

theorem {size_range.endpoint} {{n k : ℕ}}
    (hn : {size_range.first} ≤ n) (hN : n ≤ {size_range.last}) (hlo : 2*k ≤ n) (hhi : n+1 < 3*k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  have hk : {k_min} ≤ k := by omega
  have hK : k ≤ {k_max} := by omega
  interval_cases k
{cases}

#print axioms {size_range.endpoint}
end RepositoryQuotientAudit
'''


def plan(size_range):
    ordered = {}
    frozen = set()
    for root in (size_range.certificate_module, 'FiniteTwoCyclePrefixRows'):
        sources, pinned = BASE['plan'](root, {root}, DIRS)
        ordered.update(sources)
        frozen.update(pinned)
    WIDE['apply_fourier_ports'](ordered)
    return ordered, frozen


def lane_ranges(size_range):
    lanes = [[] for _ in range(size_range.lanes)]
    costs = [0] * size_range.lanes
    weighted = []
    for k, first, last in ranges(size_range):
        windows = sum(4 if n <= 204 else 5 for n in range(first, last+1))
        weighted.append((2 * windows + 90, k, first, last))
    for cost, k, first, last in sorted(weighted, reverse=True):
        lane = min(range(size_range.lanes), key=costs.__getitem__)
        costs[lane] += cost
        lanes[lane].append((k, first, last))
    return tuple(tuple(sorted(lane)) for lane in lanes)


def staged_sources(size_range, domain):
    for k, first, last in domain:
        yield f'{size_range.stem}DataK{k}', GENERATE['group_numeric'](k, first, last, stem=size_range.stem), set()
        yield f'{size_range.stem}ProofK{k}', GENERATE['group_proof'](k, first, last, stem=size_range.stem,
            certificate_module=size_range.certificate_module,
            certificate_theorem=size_range.certificate_theorem), {'original_pairs'}


def prepare(project, retained, size_range):
    ordered, frozen = plan(size_range)
    checked = CHECKED | {size_range.certificate_module}
    if size_range == LOWER:
        checked.add('LowerSizeTwoCycleDeterminant')
    BASE['start'](project, retained, COMMON)
    BASE['compile_closure'](project, ordered, frozen, new=checked, strict=True,
        final=f'RepositoryQuotientAudit.{size_range.certificate_theorem}')
    return project / '.lake/build/lib/lean'


def lane_directory(evidence, lane):
    return evidence / f'finite-two-cycle-objects-{lane}'


def lane_check(project, retained, evidence, lane, size_range):
    started = perf_counter()
    destination = lane_directory(evidence, lane)
    destination.mkdir(parents=True)
    objects = prepare(project, retained, size_range)
    domain = lane_ranges(size_range)[lane]
    manifest = {}
    for name, source, axioms in staged_sources(size_range, domain):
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


def join(project, retained, evidence, size_range):
    objects = prepare(project, retained, size_range)
    for lane, domain in enumerate(lane_ranges(size_range)):
        directory = lane_directory(evidence, lane)
        manifest = json.loads((directory / 'manifest.json').read_text())
        expected = {name: sha256(source.encode('utf-8')).hexdigest()
                    for name, source, _ in staged_sources(size_range, domain)}
        if set(manifest) != set(expected):
            raise ValueError(f'Unexpected module set in lane {lane}')
        for name, source in expected.items():
            obj = directory / f'{name}.olean'
            if manifest[name] != {'source': source, 'object': sha256(obj.read_bytes()).hexdigest()}:
                raise ValueError(f'Source or object hash mismatch for {name}')
            copyfile(obj, objects / obj.name)
            print(f'Loaded checked lane {lane} input {name}: {manifest[name]}', flush=True)
    name = size_range.joined_module
    (project / f'{name}.lean').write_text(join_source(size_range))
    AUDIT(project, name, {size_range.endpoint})
    print(f'PASS: {sum(last+1-first for _,first,last in ranges(size_range))} original adjacent pairs', flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('project', type=Path, nargs='?')
    parser.add_argument('--retained-imports', type=Path)
    parser.add_argument('--evidence', type=Path)
    parser.add_argument('--lane', type=int)
    parser.add_argument('--lower-range', action='store_true')
    parser.add_argument('--plan', action='store_true')
    args = parser.parse_args()
    size_range = LOWER if args.lower_range else UPPER
    if args.lane is not None and args.lane not in range(size_range.lanes):
        parser.error('lane number outside the selected range')
    if args.plan:
        ordered, frozen = plan(size_range)
        print(f'{len(ordered)} common modules and {len(frozen)} frozen imports')
        for lane, domain in enumerate(lane_ranges(size_range)):
            pairs = sum(last+1-first for _,first,last in domain)
            print(f'Lane {lane}: {len(domain)} cutoffs, {pairs} pairs')
        domain = ranges(size_range)
        print(f'{sum(last+1-first for _,first,last in domain)} pairs, {2*len(domain)+1} generated modules')
    elif args.project is None or args.evidence is None:
        parser.error('a fresh project directory and an evidence directory are required')
    else:
        archive = args.retained_imports.resolve(strict=True) if args.retained_imports is not None else None
        if args.lane is None:
            join(args.project.resolve(), archive, args.evidence.resolve(), size_range)
        else:
            lane_check(args.project.resolve(), archive, args.evidence.resolve(), args.lane, size_range)
