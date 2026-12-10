"""Independent finite regression using Sylvester determinants and Boolean ANF."""
from itertools import permutations
from functools import reduce
from operator import xor

PERMS = tuple(permutations(range(4)))


def check(n, modulus):
    size = 1 << n

    def multiply(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            y >>= 1
            x <<= 1
            if x >= size:
                x ^= modulus
        return z

    table = [[multiply(x, y) for y in range(size)] for x in range(size)]
    # Every nonzero element is a unit, and the basis variable has full orbit.
    assert all(1 in row for row in table[1:])
    square = [table[x][x] for x in range(size)]
    z, orbit = 2, set()
    while z not in orbit:
        orbit.add(z)
        z = square[z]
    assert len(orbit) == n and z == 2

    def quadratic(x, y, a):
        return square[x] ^ square[y], table[x][y], table[square[x]][square[y]] ^ a

    def resultant(p, q):
        rows = ((*p, 0), (0, *p), (*q, 0), (0, *q))
        return reduce(xor, (table[table[rows[0][i]][rows[1][j]]]
                                 [table[rows[2][k]][rows[3][l]]]
                            for i, j, k, l in PERMS))

    def anf(values):
        v = values.copy()
        for i in range(12):
            bit = 1 << i
            for mask in range(4096):
                if mask & bit:
                    v[mask] ^= v[mask ^ bit]
        return v

    for a, c in [(1, 1), (3, size - 1), (size - 2, 2)]:
        values = [resultant(quadratic(t & 15, t >> 4 & 15, a),
                            quadratic(t >> 8, c, a)) for t in range(4096)]
        # Columns of the leading coefficient matrix over the binary field.
        pivots = {}
        for mask, coeff in enumerate(anf(values)):
            if mask.bit_count() > 6:
                assert not coeff
            if mask.bit_count() != 6:
                continue
            while coeff:
                j = coeff.bit_length() - 1
                if j not in pivots:
                    pivots[j] = coeff
                    break
                coeff ^= pivots[j]
        assert len(pivots) == n
        product = anf([table[t & 15][v] for t, v in enumerate(values)])
        assert all(not v for t, v in enumerate(product) if t.bit_count() > 6)
        print(f'n={n} m=3 k=4 a={a} c={c} rank={n} first fall=7')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    for args in [(4, 0x13), (5, 0x25), (6, 0x43), (7, 0x83)]:
        check(*args)
