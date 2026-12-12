"""Rebuild the K2,3 domain, prices, ordered exceptions, literal covers, and star overlaps."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import sys
sys.dont_write_bytecode = True
from catalogue import MISSING, check, known_graph
from first_stage import singletons
from gluing import packing_check, sides, verify


def run(high, templates, literals, glued, cxx, work, reference):
    sys.path.insert(0, str(high / 'missing-fork'))
    import replay
    rows, domain, exceptions = replay.compare_sites(cxx, work, 'k23', tuple(sorted(MISSING)), templates)
    single = singletons(high, rows, work, cxx)
    census, adjacent = check(work / 'sites.txt', exceptions, reference)
    positive = [json.loads(l) for l in (literals/'witnesses.jsonl').read_text().splitlines()]
    pending = json.loads((literals/'unresolved.json').read_text())
    live = {i: [list(r) for r in rows] for i, rows, _ in adjacent}
    seen = {}
    for i, rows, *rest in positive + pending:
        assert i not in seen and rows == live[i]
        seen[i] = True
        if rest:
            assert len(rest) == 2
            p, x = rest
            result = packing_check(sides(known_graph(rows)), {'packing': p, 'selected': x}, {0, 1})
            assert result['saturated_offstar'] == []
    assert seen.keys() == live.keys() and len(positive) == 704 and len(pending) == 8
    result = verify(pending, glued)
    assert all(result[i]['full_maps'] == result[i]['star_maps'] for i in result)
    assert {i: s['graphs'] for i, s in result.items() if s['graphs']} == {413: 3, 26625: 1}
    return dict(domain=domain, singletons=single, pairs=census, positives=len(positive),
                unresolved=len(pending), reroots=result)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--high', default=Path(__file__).resolve().parents[2], type=Path, help='repository topics/tuza/high-codegree directory')
    ap.add_argument('--templates', default=Path(__file__).resolve().parents[1]/'certificates/core-templates.txt.gz', type=Path, help='checked seven-vertex core templates, gzip text')
    ap.add_argument('--literals', default=Path(__file__).resolve().parents[1]/'two-center', type=Path, help='directory with witnesses.jsonl and unresolved.json')
    ap.add_argument('--glued', default=Path(__file__).resolve().parents[1]/'certificates/glued.json', type=Path, help='combined three-center certificate file')
    ap.add_argument('--compare-survivors', type=Path, help='optional full exploratory catalogue')
    ap.add_argument('--cxx', default='c++')
    ap.add_argument('--save', type=Path)
    args = ap.parse_args()
    if not __debug__:
        ap.error('enable assertions')
    with TemporaryDirectory(prefix='tuza-k23-review-') as directory:
        record = run(args.high.resolve(), args.templates, args.literals, args.glued,
                     args.cxx, Path(directory), args.compare_survivors)
    if args.save:
        args.save.write_text(json.dumps(record, indent=2) + '\n')
    print(json.dumps(record, sort_keys=True))
