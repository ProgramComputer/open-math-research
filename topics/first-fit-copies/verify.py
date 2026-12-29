"""Check the repeated First Fit witness, preserving item identity."""

SIZES = (12, 28, 41, 42, 43)
CAP = 83


def check(r):
    n = 6 * r
    # Identity is (size, position in that size block).
    items = [(x, i) for x in SIZES for i in range(n)]
    online = []
    for t in range(2):
        for item in items:
            for b in online:
                if item not in b and sum(x for x, _ in b) + item[0] <= CAP:
                    b.append(item)
                    break
            else:
                online.append([item])
        assert len(online) == (19 if t == 0 else 34) * r
    opt = [[(x, i) for x in pattern]
           for t in range(2) for i in range(n)
           for pattern in ((12, 28, 43), (41, 42))]
    for bins in [online, opt]:
        assert sorted(item for b in bins for item in b) == sorted(2 * items)
        assert all(len(set(b)) == len(b) for b in bins)
        assert all(sum(x for x, _ in b) <= CAP for b in bins)
    assert 2 * sum(x for x, _ in items) == CAP * len(opt)
    assert 8 * len(online) - 11 * len(opt) == 8 * r
    print(f"r={r}: First Fit {len(online)}, optimum {len(opt)}")


if __name__ == '__main__':
    for r in (1, 2, 3, 7, 12):
        check(r)
