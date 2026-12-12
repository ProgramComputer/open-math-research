"""Rebuild the K2,3 core catalogue and replay the tight-edge matching proof."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from review.catalogue import MISSING, check as audit_catalogue
from overlaps import replay as audit_overlaps

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'missing-fork'))
from replay import compare_sites


def check_residuals():
    local = HERE / 'two-center'
    subprocess.run([sys.executable, '-B', str(local / 'verify.py')], check=True)
    direct = [json.loads(s) for s in (local / 'witnesses.jsonl').read_text().splitlines()]
    residual = json.loads((local / 'unresolved.json').read_text())
    expected = {index: pair for index, pair, *_ in direct + residual}
    audit_overlaps()
    return expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cxx', default='c++')
    parser.add_argument('--residual-only', action='store_true', help='start from the 712 archived pairs')
    args = parser.parse_args()
    if not __debug__:
        parser.error('enable Python assertions')
    expected = check_residuals()
    if args.residual_only:
        return
    with TemporaryDirectory(prefix='tuza-tight-matching-') as tmp:
        work = Path(tmp)
        compare_sites(args.cxx, work, 'triangle_edge', sorted(MISSING), HERE / 'certificates/core-templates.txt.gz')
        report, adjacent = audit_catalogue(work / 'sites.txt', work / 'exceptions.txt', None)
        reference = json.loads((HERE / 'certificates' / 'counts.json').read_text())
        # JSON normalizes integer keys and tuples to the form used on disk.
        if json.loads(json.dumps(report)) != reference:
            raise ValueError('regenerated catalogue totals differ')
        archived = json.loads((HERE / 'certificates' / 'adjacent.json').read_text())
        if json.loads(json.dumps(adjacent)) != archived:
            raise ValueError('regenerated records or additional spoke identities differ')
        if {i: pair for i, pair, _ in archived} != expected:
            raise ValueError('literal certificates do not partition the regenerated domain')
        print('All 712 cases have a reduction. No two six-four-clique edges share an endpoint.')


if __name__ == '__main__':
    main()
