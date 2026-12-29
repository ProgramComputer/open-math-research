"""Check three switching examples by exhaustive word enumeration.

Python 3.10 or later, standard library only. Run with assertions enabled.
Optional argument: path to the formal delay certificate DelayTable.lean.
The independent search does not use the Bellman recursion or certificate.
"""
from collections import Counter
from pathlib import Path
import re
import sys


def check_words(model, m):
    """Enumerate by prefix counts and integrate rate differences to completions."""
    is_delay = model == 'delay'
    discounted = model == 'discount'
    tandem = model != 'parity'
    letters = 'ACBD' if is_delay else 'ACB'

    # A completed service removes the rate of its queue and adds that
    # of its successor. In the discounted example use units of 2 log 2.
    if is_delay:
        assert m == 3
        drops = (-1, 2, -4, 5)
        setups = (2, 1, 4, 2)
        times = (3, 3, 2, 2)
        charges = (0, 0, 0, 0)
        final = (3, 4, 5, 5)
        prefixes = ('C', 'CBBDDAACC')
        expected = 'CBBDDAACCACBDBDBD'
    elif discounted:
        drops = (-22, 22, 1)
        times = (1, 1, 1)
        setups = (0, 0, 0)
        charges = (1, 1, 13)
        final = (m, m + 1, m + 2, 0)
        prefixes = ('C', 'CBBACAC') if m == 3 else ()
        expected = 'C' + 'BBACAC' * (m // 2) + ('ACBBB' if m % 2 else 'BB')
    else:
        assert model == 'parity'
        drops = (0, 8, 2)
        times = (1, 1, 1)
        setups = (0, 0, 0)
        charges = (1, 1, 3)
        final = (m, 1, m + 1, 0)
        prefixes = ('C',)
        expected = ('CABB' if m % 2 else 'CB') + 'AABB' * (m // 2)

    length = sum(final)
    counts = Counter()
    representative = {}
    by_prefix = {}

    def visit(count, word, last, t, cost):
        a, c, b, d = count
        if a > m or c > (1 + a if tandem else 1):
            return
        if b > (1 + c if tandem else a + c) or d > (b if is_delay else 0):
            return
        if count == final:
            counts[cost] += 1
            representative.setdefault(cost, word)
            for prefix in prefixes:
                if word.startswith(prefix):
                    key = word[:len(prefix) + 1]
                    by_prefix[key] = min(cost, by_prefix.get(key, cost))
            return
        for j, letter in enumerate(letters):
            if count[j] == final[j]:
                continue
            end = t + times[j] + (0 if last == j else setups[j])
            fee = 0 if last == j else charges[j]
            if discounted:
                # Scale by 2^(length-1). The integrated holding factor
                # is 2(1-2^(-end)) before scaling.
                increment = drops[j] * (2**length - 2**(length - end))
                increment += fee * 2**(length - 1 - t)
            else:
                increment = drops[j] * end + fee
            following = count[:j] + (count[j] + 1,) + count[j + 1:]
            visit(following, word + letter, j, end, cost + increment)

    visit((0, 0, 0, 0), '', None, 0, 0)
    low, second = sorted(counts)[:2]
    total = sum(counts.values())
    assert counts[low] == 1 and representative[low] == expected
    if model == 'parity':
        assert low == 2 * m * m + 9 * m + 16
        assert by_prefix['CA'] - by_prefix['CB'] == (1 if m % 2 == 0 else -1)
    elif is_delay:
        assert (total, low, second) == (583440, 447, 448)
        assert representative[second] == 'CBBDDAACCBDACBDBD'
        assert by_prefix == {'CA': 449, 'CB': 447, 'CBBDDAACCA': 447, 'CBBDDAACCB': 448}
    elif m == 3:
        assert (total, low, second) == (2112, 83605, 83606)
        assert representative[second] == 'CBBACACBBACB'
        assert by_prefix == {'CA': 83787, 'CB': 83605, 'CBBACACA': 83605, 'CBBACACB': 83606}
    print(model, m, total, (low, expected), (second, representative[second]), by_prefix)


def check_table(path):
    """Check the data and all branch references in the generated Lean table."""
    certificates = {'terminal': ((0, 0, 0, 0), 'D', 0, '')}
    references = set()
    labels = 'ACBD'
    entries = 0
    unique = 0
    source = path.read_text()
    rows = [block for block in source.split('\n\n') if block.startswith('theorem ')]
    assert len(rows) == source.count('theorem ') == 265
    for block in rows:
        header, proof = block.splitlines()
        match = re.fullmatch(
            r'theorem (s\d+|root) : Safe ⟨(\d+,\d+,\d+,\d+),(none|some [ACBD])⟩ '
            r'(\d+) (none|\(some \[[ACBD,]+\]\)) :=', header)
        assert match, header
        label, coords, loc, value, suffix = match.groups()
        assert label not in certificates
        state = tuple(map(int, coords.split(',')))
        assert any(state)
        last = None if loc == 'none' else loc[-1]
        value = int(value)
        forced = None if suffix == 'none' else suffix[7:-2].replace(',', '')
        choices = re.findall(r'\(off rfl\)|\(live (?:s\d+|terminal) \(by decide \+kernel\)\)', proof)
        assert len(choices) == 4 and proof == '  combine (by decide +kernel) ' + ' '.join(choices)
        scores = []
        rate = sum(n * c for n, c in zip(state, (2, 3, 1, 5)))
        for j, branch in enumerate(choices):
            if state[j] == 0:
                assert branch == '(off rfl)'
                continue
            assert branch.startswith('(live ')
            key = branch.split()[1]
            references.add(key)
            entries += 1
            next_state, next_last, bound, rest = certificates[key]
            expected = list(state)
            expected[j] -= 1
            if j < 3:
                expected[j + 1] += 1
            assert next_state == tuple(expected) and next_last == labels[j]
            duration = (3, 3, 2, 2)[j] + (0 if last == labels[j] else (2, 1, 4, 2)[j])
            score = duration * rate + bound
            scores.append(score)
            if forced is not None and score == value:
                assert rest is not None and forced == labels[j] + rest
        assert value == min(scores)
        if forced is not None:
            unique += 1
            assert scores.count(value) == 1
        certificates[label] = state, last, value, forced
    assert certificates['root'] == ((3, 1, 1, 0), None, 447, 'CBBDDAACCACBDBDBD')
    assert references == set(certificates) - {'root'}
    assert len({(x, j) for x, j, _, _ in certificates.values()}) == 266
    print('Delay table:', len(rows), 'nonterminal rows,', entries, 'live branches,',
          unique, 'nonterminal rows with unique suffixes certified.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    if len(sys.argv) > 2:
        raise SystemExit('Usage: python3 completion_audit.py [path/to/DelayTable.lean]')
    for m in range(6):
        check_words('discount', m)
    for m in range(1, 10):
        check_words('parity', m)
    check_words('delay', 3)
    if len(sys.argv) == 2:
        check_table(Path(sys.argv[1]))
