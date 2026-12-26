"""Second calculation of the residuals in check_continuous.py.

Use the same input models and candidate multipliers. Recompute the error
with exact signed-radix polynomial multiplication and separate error sums.
"""

import check_continuous as proof


def pack(model, radix):
    value = 0
    for coefficient in reversed(model.a):
        value = value * radix + coefficient
    return value


def verify(polys, multipliers):
    scale = 4 * proof.S**2
    bound = scale
    uncertainty = 0
    for p, m in zip(polys, multipliers, strict=True):
        pn = sum(abs(a) for v in p.values() for a in v.a)
        mn = sum(abs(a) for w in m.values() for a in w.a)
        if any(w.r != 0 for w in m.values()):
            raise ValueError("multiplier has uncertainty")
        bound += 4 * pn * mn
        uncertainty += 4 * sum(v.r for v in p.values()) * mn

    # At every spatial frequency, every signed coefficient has modulus
    # at most bound. A radix greater than twice that prevents carries.
    radix = 1 << (2 * bound).bit_length()
    rows = {(0, 0): -scale}
    for p, m in zip(polys, multipliers, strict=True):
        packed = {ij: pack(v, radix) for ij, v in p.items()}
        for (k, l), w in m.items():
            coef = pack(w, radix)
            for (i, j), val in packed.items():
                prod = val * coef
                for x in (i - k, i + k):
                    for y in (j - l, j + l):
                        key = (abs(x), abs(y))
                        rows[key] = rows.get(key, 0) + prod

    err = uncertainty
    for row in rows.values():
        while row:
            digit = (row + radix // 2) % radix - radix // 2
            err += abs(digit)
            row = (row - digit) // radix
    if 20 * err >= 19 * scale:
        raise ValueError("residual too large")
    return err


if __name__ == "__main__":
    results = []
    proof.check_identity = lambda p, m: results.append(verify(p, m))
    count = 0
    for n in range(4, 17):
        left = 0
        for depth in proof.PARTITIONS[n]:
            right = left + proof.S // 2**depth
            proof.check(n, left, right)
            left = right
            count += 1
        if left != proof.S:
            raise ValueError("partition incomplete")
    print(f"{count} intervals, {len(results)} identities")
    print(f"Maximum error bound {max(results)}/{4 * proof.S**2}")
