"""Compare the independently reconstructed categories and exact literal keys."""
import json
from pathlib import Path
import sys

review = Path(sys.argv[1])
portable = Path(sys.argv[2])
actual = (review/'independent.tsv').read_text().splitlines()
expected = (portable/'expected.tsv').read_text().splitlines()
assert len(actual) == len(expected) == 20
totals = [[0, 0] for _ in range(4)]


def pair(s):
    return tuple(map(int, s.split('/')))


for a, e in zip(actual, expected):
    typ, *rest = a.split()
    i, j, k, all_, compare_only, admissible, single, double, literal = e.split()
    assert typ == i+j+k
    categories = [pair(s) for s in rest]
    assert [pair(single), pair(double), pair(literal)] == categories[1:]
    assert tuple(map(sum, zip(*categories[1:]))) == pair(admissible)
    assert tuple(map(sum, zip(*categories))) == pair(all_)
    for index, (orbits, words) in enumerate(categories):
        totals[index][0] += orbits
        totals[index][1] += words
keys = {(t, int(s)) for t, s, n in
        (l.split() for l in (review/'residual.txt').read_text().splitlines())}
literal_keys = {( ''.join(map(str, r['types'])), r['cross']) for r in
                map(json.loads, (portable/'literals.jsonl').read_text().splitlines())}
assert keys == literal_keys
print('Rejected, one-apex, two-apex, literal (orbits and words)', totals)
