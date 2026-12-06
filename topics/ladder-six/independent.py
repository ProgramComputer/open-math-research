"""Independent whole-piece enumeration and site-mask packing count."""
from collections import Counter
from functools import cache

CAP, COLUMNS = 6, 89
WIDTH = CAP + 1
# Sites in column-major order. A connected piece with at most CAP edges
# cannot reach a column more than CAP away from its first occupied column.
EDGES = [(2*c, 2*c+1) for c in range(WIDTH)]
EDGES += [(2*c+r, 2*c+r+2) for c in range(WIDTH-1) for r in range(2)]
MASKS = [1 << a | 1 << b for a, b in EDGES]


def anchored_pieces(anchor):
    level = {1 << i: mask for i, mask in enumerate(MASKS)
             if mask & (1 << anchor) and not mask & ((1 << anchor)-1)}
    by_sites = Counter()
    for size in range(1, CAP+1):
        by_sites.update(level.values())
        if size == CAP:
            break
        new_level = {}
        for edges, sites in level.items():
            for i, mask in enumerate(MASKS):
                if (not edges & (1 << i) and sites & mask
                        and not mask & ((1 << anchor)-1)):
                    new_level[edges | (1 << i)] = sites | mask
        level = new_level
    return tuple(by_sites.items())


PIECES = tuple(anchored_pieces(row) for row in range(2))


@cache
def count(columns, unavailable):
    if columns == 0:
        return (1,)
    if unavailable & 3 == 3:
        return count(columns - 1, unavailable >> 2)
    anchor = unavailable & 1
    result = list(count(columns, unavailable | 1 << anchor))
    for sites, multiplicity in PIECES[anchor]:
        if sites.bit_length() > 2*columns or sites & unavailable:
            continue
        suffix = count(columns, unavailable | sites)
        result.extend([0] * (len(suffix) + 1 - len(result)))
        for k, number in enumerate(suffix, 1):
            result[k] += multiplicity * number
    return tuple(result)


def output():
    coefficients = count(COLUMNS, 0)
    assert len(coefficients) == COLUMNS + 1 and coefficients[0] == 1
    assert coefficients[1] == 27629
    a, b, c = (sum(coefficients[k] * derivative(k, j) *
                   (-33)**(k-j) * 5**(COLUMNS-k+j)
                   for k in range(j, len(coefficients)))
               for j in range(3))
    numerator = b*b - a*c
    assert numerator < 0
    print("anchor edge-set counts:", *(sum(dict(p).values()) for p in PIECES))
    print("degree, linear coefficient:", len(coefficients)-1, coefficients[1])
    print("Laguerre numerator at -33/5 with denominator 5^178:", numerator)


def derivative(k, j):
    return (1, k, k*(k-1))[j]


if __name__ == "__main__":
    output()
