"""Check the local packing and charging claims. No graph geometry is assumed."""
from itertools import combinations


def pairs(vertices):
    return set(combinations(sorted(vertices), 2))


def check(size):
    vertices = range(size)
    triangles = [pairs(t) for t in combinations(vertices, 3)]
    if size == 4:
        packings = triangles
        original = pairs((0, 1, 2))
    else:
        packings = [a | b for a, b in combinations(triangles, 2) if not a & b]
        original = pairs((0, 1, 2)) | pairs((0, 3, 4))
    unused = pairs(vertices) - original
    assert len(packings) == {4: 4, 5: 15}[size]
    masks = discounts = 0
    for w in vertices:
        requests = {e for e in original if w in e}
        if not requests:
            continue
        for count in range(len(unused) + 1):
            for conflicts in combinations(unused, count):
                masks += 1
                blocked = {e for e in requests if
                           all(p.intersection(conflicts) or e in p for p in packings)}
                remote = [e for e in conflicts if w not in e]
                if not remote:
                    assert not blocked or (size == 5 and count == 2 and len(blocked) <= 2)
                else:
                    assert len(blocked) <= 2 * len(remote)
                for n in remote:
                    discounts += 1
                    possible = [e for e in blocked if set(n).isdisjoint(e)]
                    assert len(possible) <= 2 * len(remote) - 1
    for edge in original:
        options = [p for p in packings if edge not in p]
        if size == 5:
            minimal = [p for p in options if len(p - original) == 2]
            assert any((a - original).isdisjoint(b - original)
                       for a, b in combinations(minimal, 2))
            for e in unused:
                assert any(e not in p for p in minimal)
            for w in vertices:
                if w == 0:
                    continue
                assert any(sum(w in e for e in p) == 2 and
                           sum(w in e for e in p - original) <= 1 for p in minimal)
        for e in pairs(vertices):
            if set(e).intersection(edge):
                assert any(e not in p for p in options)
    print(f"K{size} passed for {len(packings)} packings, {masks} root and conflict sets, "
          f"{discounts} choices of discounted contact")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for size in (4, 5):
        check(size)
