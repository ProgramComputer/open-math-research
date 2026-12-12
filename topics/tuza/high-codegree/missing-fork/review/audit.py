"""Recheck the missing-fork core, pivot certificates, singleton and orbit filters."""
import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
from third_star import Chamber, check_boxes, check_orbits, read_star
from singleton_review import check_domain
from templates import check


def central_links(topic, live, indices):
    totals = Counter()
    by_pivot_count = [Counter() for _ in range(3)]
    pairs = []
    for index in indices:
        path = topic / 'certificates' / f'pair-{index:02}.jsonl.gz'
        with gzip.open(path, 'rt') as records:
            subtotal = Counter()
            by_count = []
            for k in range(3):
                n = int(next(records))
                assert n > 0
                witnesses = (json.loads(next(records)) for _ in range(n))
                chamber = Chamber(*read_star(live[index], k))
                finding = check_boxes(chamber, witnesses)
                assert finding.get('packing', 0) + finding.get('impossible', 0) == n
                subtotal.update(finding)
                by_pivot_count[k].update(finding)
                by_count.append(finding)
            assert records.readline() == ''
        print(f'pair {index}: {dict(subtotal)}', flush=True)
        totals.update(subtotal)
        pairs.append(dict(index=index, additional_neighbors=by_count, **subtotal))
    return dict(checked_pairs=pairs, by_additional_neighbors=list(map(dict, by_pivot_count)),
                aggregate=dict(totals))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--topic', type=Path, default=Path(__file__).resolve().parents[1],
                        help='missing-fork topic directory')
    parser.add_argument('--cxx', default='c++')
    parser.add_argument('--replay-work', type=Path, help='directory with sites.txt and exceptions.txt from replay.check')
    parser.add_argument('--rebuild', action='store_true', help='rebuild the parent package in temporary storage and check its intermediate outputs')
    parser.add_argument('--pairs', nargs='+', type=int, help='audit a subset of the packaged pair indices')
    parser.add_argument('--record', type=Path, help='write this run’s JSON result')
    args = parser.parse_args()
    if not __debug__:
        parser.error('assertions must be enabled')
    if args.rebuild and args.replay_work:
        parser.error('choose one source of intermediate outputs')
    topic = args.topic.resolve()
    live = json.loads((topic / 'certificates' / 'residual-sites.json').read_text())
    assert len(live) == 23
    totals = dict(core_templates=check(topic / 'certificates' / 'core-templates.txt.gz'))
    indices = list(range(len(live))) if args.pairs is None else args.pairs
    if len(indices) != len(set(indices)) or any(i not in range(len(live)) for i in indices):
        parser.error('pair indices must be distinct integers from 0 through 22')
    totals.update(central_links(topic, live, indices))
    with TemporaryDirectory(prefix='tuza-fork-review-') as scratch_dir:
        scratch = Path(scratch_dir)
        work = args.replay_work
        if args.rebuild:
            sys.path.insert(0, str(topic))
            import replay
            replay.check(args.cxx, scratch)
            work = scratch
        if work is not None:
            with (work / 'sites.txt').open() as sites:
                retained = [tuple(map(int, line.split())) for line in sites]
            with (work / 'exceptions.txt').open() as records:
                totals['fixed_star_orbits'] = check_orbits(records, retained, live)
            singleton = scratch / 'singleton-review'
            subprocess.run([args.cxx, '-O3', '-std=c++20', str(Path(__file__).with_name('singletons.cpp')),
                            '-o', str(singleton)], check=True)
            totals['domain'] = check_domain(topic.parent / 'adaptive-missing-paw' / 'review', retained, singleton)
    if args.record:
        args.record.write_text(json.dumps(totals, indent=2) + '\n')
    print(json.dumps({k: v for k, v in totals.items() if k != 'checked_pairs'}, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
