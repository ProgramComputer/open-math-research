"""Check the degree restriction on endpoints of an edge lying in six four-cliques."""
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import gzip
import json
import sys

HERE = Path(__file__).resolve().parent
MATCHING = HERE.parent
HIGH = MATCHING.parent
DATA = HERE / 'certificates'

sys.path.insert(0, str(MATCHING))
from overlaps import boundary, forced_graph, neighbors, verify_packing
from review.catalogue import MISSING, adjacent_spokes, check as check_catalogue, known_graph

sys.path.insert(0, str(HIGH / 'missing-path'))
from pivotal import Pivot, check_pair, structural_reason


class EndpointPivot(Pivot):
    graph_from_sites = staticmethod(forced_graph)

    @staticmethod
    def structural_obstruction(graph):
        previous = structural_reason(graph)
        if previous:
            return previous
        occupied = set()
        for a, b in graph:
            pages = neighbors(graph, a) & neighbors(graph, b)
            if len(pages) != 5 or len(boundary(pages) & graph) != 6:
                continue
            if a in occupied or b in occupied:
                return 'two six-four-clique edges share an endpoint'
            occupied.update((a, b))
        return None


def check_data():
    sites = {}
    strata = Counter()
    for filename in ('two-center.jsonl', 'saturated.jsonl'):
        with (DATA / filename).open() as stream:
            for line in stream:
                index, pair, packing, selection = json.loads(line)
                if index in sites:
                    raise ValueError(f'duplicate index {index}')
                sites[index] = pair
                verify_packing(forced_graph(pair), {0, 1},
                               {'packing': packing, 'selected': selection})
                strata[filename] += 1
    counts = Counter()
    pivot_rows = json.loads((DATA / 'pivots.json').read_text())
    expected_files = {f'pivot-{index:04}.jsonl.gz' for index, _ in pivot_rows}
    if expected_files != {p.name for p in DATA.glob('pivot-*.jsonl.gz')}:
        raise ValueError('pivot files differ from their index')
    for index, pair in pivot_rows:
        if index in sites:
            raise ValueError(f'duplicate pivot {index}')
        sites[index] = pair
        with gzip.open(DATA / f'pivot-{index:04}.jsonl.gz', 'rt') as stream:
            result = check_pair(index, pair, stream, EndpointPivot)
        counts.update(result)
        print(f'pivot {index}: {result}', flush=True)
    if (strata['two-center.jsonl'], strata['saturated.jsonl'], len(pivot_rows)) != (1038, 12, 36):
        raise ValueError('unexpected partition')
    print(f'1050 two-center pairs and 36 pivot pairs; pivot totals {dict(counts)}', flush=True)
    return sites


def compare_domain(live, archived):
    recovered = {}
    degrees = Counter()
    for i, pair in enumerate(live):
        adj = known_graph(pair)
        low, high = sorted(adj[j].bit_count() for j in (0, 1))
        if low < 11 and not adjacent_spokes(adj):
            recovered[i] = [list(side) for side in pair]
            degrees[low, high] += 1
    if recovered != archived or degrees != {(9, 11): 971, (10, 11): 115}:
        raise ValueError('witnesses differ from regenerated low-endpoint domain')
    print('All 971 degree-(9,11) and 115 degree-(10,11) records covered.', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cxx', default='c++')
    parser.add_argument('--residual-only', action='store_true', help='check the archived pairs directly')
    args = parser.parse_args()
    if not __debug__:
        parser.error('enable assertions')
    archived = check_data()
    if args.residual_only:
        return
    sys.path.insert(0, str(HIGH / 'missing-fork'))
    from replay import compare_sites
    with TemporaryDirectory(prefix='tuza-endpoint-degrees-') as directory:
        work = Path(directory)
        compare_sites(args.cxx, work, 'triangle_edge', sorted(MISSING),
                      MATCHING / 'certificates/core-templates.txt.gz')
        check_catalogue(work / 'sites.txt', work / 'exceptions.txt', None,
                        inspect_survivors=lambda live: compare_domain(live, archived))


if __name__ == '__main__':
    main()
