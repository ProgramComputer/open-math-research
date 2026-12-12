"""Regenerate the missing-path catalogue and check all reviewed pair witnesses."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
from pivotal import PAIR_MODULE, check_all, structural_reason

FORK = HERE.parent / 'missing-fork'
sys.path.insert(0, str(FORK))
from replay import compare_sites

ABSENT = ((0, 1), (1, 2), (2, 3), (3, 4))


def residual_sites(retained, exceptions):
    canonical = PAIR_MODULE['canonical_pair']
    graph = PAIR_MODULE['graph']
    pairs = set()
    count = 0
    for line in exceptions.read_text().splitlines():
        a, b, order = map(int, line.split())
        if not (0 <= a < len(retained) and 0 <= b < len(retained) and order in (0, 1)):
            raise ValueError('invalid exception index')
        other = retained[b]
        if order:
            other = (other[0], *reversed(other[1:]))
        pairs.add(canonical((retained[a], other)))
        count += 1
    statuses = {pair: structural_reason(graph(pair)) for pair in pairs}
    print('Ordered exceptions:', count, 'orbit exclusions:', Counter(statuses.values()), flush=True)
    return sorted(p for p, reason in statuses.items() if reason is None)


def run(cxx, pivot_only):
    literal = HERE / 'two-center'
    pairs = [tuple(map(tuple, row)) for row in json.loads((literal / 'pairs.json').read_text())]
    if not pivot_only:
        with TemporaryDirectory(prefix='tuza-missing-path-') as temp:
            retained, _, exceptions = compare_sites(cxx, Path(temp), 'house', ABSENT,
                                                   HERE / 'certificates/core-templates.txt.gz')
            if pairs != residual_sites(retained, exceptions):
                raise ValueError('bundled pair keys differ from the regenerated residual catalogue')
    report = json.loads(subprocess.check_output([sys.executable, '-B', str(literal / 'verify.py')]))
    print('Explicit two-center or saturated-edge witnesses:', report['certified_ids'], flush=True)
    remaining = set(report['remaining_ids'])
    compact = HERE / 'anchor-matchings'
    compact_ids = {int(key) for key in json.loads((compact / 'pairs.json').read_text())}
    if len(pairs) != 1587 or report['certified_ids'] != 1488 or not compact_ids <= remaining:
        raise ValueError('inconsistent partition of residual pairs')
    totals = check_all(pairs, remaining - compact_ids)
    print('Labelled pivot assignments and witnesses:', json.dumps(totals, sort_keys=True), flush=True)
    subprocess.run([sys.executable, '-B', str(compact / 'verify.py'), '--catalogue',
                    str(literal / 'pairs.json'), '--cxx', cxx], check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cxx', default='c++')
    parser.add_argument('--pivot-only', action='store_true',
                        help='start from the bundled residual site pairs')
    args = parser.parse_args()
    if not __debug__:
        parser.error('Python assertions must be enabled')
    run(args.cxx, args.pivot_only)
