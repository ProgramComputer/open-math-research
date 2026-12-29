"""Exact check of the discounted tandem. Python 3.9+ standard library.

One cost unit is 1/2048 at the initial state. State triples follow A,C,B.
Use python3 fixed.py --tex to print the complete suffix table.
"""
import sys

NAMES = "ACB"
INITIAL = (3, 1, 1)
FEE = (1, 1, 13)


def work(x):
    a, c, b = x
    return 3*a + 2*c + b


def step(x, j):
    assert x[j] > 0
    y = list(x)
    y[j] -= 1
    if j < 2:
        y[j+1] += 1
    return tuple(y)


def all_states():
    return sorted(((a, c, b)
                   for a in range(4)
                   for c in range(5-a)
                   for b in range(6-a-c)),
                  key=lambda x: (work(x), x))


def choices(table, x, last):
    # Each table entry includes an entry fee. Remove it for a continuation.
    return {j: d - (FEE[j] << (work(x)-1) if j == last else 0)
            for j, d in table[x].items()}


def build():
    table = {}
    for x in all_states():
        a, c, b = x
        holding = a + 23*c + b
        row = {}
        for j, count in enumerate(x):
            if count:
                after = choices(table, step(x, j), j)
                row[j] = ((holding + FEE[j]) << (work(x)-1)) + min(after.values(), default=0)
        table[x] = row
    return table


def check(table):
    assert len(table) == 48
    x, last, word = INITIAL, None, ""
    while any(x):
        values = choices(table, x, last)
        j = min(values, key=values.get)
        assert list(values.values()).count(values[j]) == 1
        if word in ("C", "CBBACAC"):
            print("After", word, x, {NAMES[k]: v for k, v in values.items()})
        word += NAMES[j]
        x = step(x, j)
        last = j
    assert word == "CBBACACACBBB"
    assert min(table[INITIAL].values()) == 83605
    # Independent enumeration by prefix counts. At t, the counts of A, C,
    # B services already completed determine the three queue lengths.
    def words(w, cost):
        t = len(w)
        a, c, b = w.count("A"), w.count("C"), w.count("B")
        lengths = (3-a, 1+a-c, 1+c-b)
        if t == 12:
            assert lengths == (0, 0, 0)
            yield cost, w
            return
        rate = sum(n*r for n, r in zip(lengths, (1, 23, 1)))
        for label, n, fee in zip(NAMES, lengths, FEE):
            if n > 0:
                pay = 0 if w.endswith(label) else fee
                yield from words(w + label, cost + (rate + pay)*2**(11-t))
    lists = sorted(words("", 0))
    assert len(lists) == 2112
    assert lists[:2] == [(83605, word), (83606, "CBBACACBBACB")]
    print(len(lists), "feasible lists. First two in units of 1/2048", lists[:2])


def tex(table):
    rows = []
    for x, row in table.items():
        fields = ["".join(map(str, x))] + [str(row.get(j, "--")) for j in range(3)]
        rows.append(" & ".join(fields))
    for left, right in zip(rows[:24], rows[24:]):
        print(left + " & " + right + r" \\")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O.")
    data = build()
    if sys.argv[1:] == ["--tex"]:
        tex(data)
    else:
        check(data)
