"""Prove the true angular placement of the archived intermediate dyadic windows."""
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess

BITS = 384
UNIT = 1 << BITS
REVISION = "97b252e4e9a8c53cda29bff6c95fb0bcbd8d8c37"
SHARDS = "topics/long-cycle-excedances/intermediate/witness-ledger/shards/"
STREAM = "8f8115d4f203840560dd74f7cf12654d0bca00561c8ff473f27ed6af3f20a73e"
ROOT = Path(__file__).resolve().parents[4]


def require(test, message):
    if not test:
        raise ValueError(message)


def ceil_div(a, b):
    return -((-a) // b)


def atan_inverse(q):
    """Alternating arctangent series at 1/q, in units of 2^-BITS."""
    lo = hi = 0
    power = q
    degree = 1
    while True:
        floor = UNIT // (degree * power)
        ceiling = ceil_div(UNIT, degree * power)
        if degree % 4 == 1:
            if ceiling <= 1:
                return lo, hi + ceiling
            lo += floor
            hi += ceiling
        else:
            if ceiling <= 1:
                return lo - ceiling, hi
            lo -= ceiling
            hi -= floor
        degree += 2
        power *= q * q


def trig(xlo, xhi, sine):
    """Alternating sine or cosine series on 0 <= x <= 1."""
    require(0 <= xlo <= xhi <= UNIT, "Taylor argument outside [0,1]")
    degree = int(sine)
    tlo, thi = (xlo, xhi) if sine else (UNIT, UNIT)
    lo, hi = tlo, thi
    subtract = True
    while True:
        den = UNIT**2 * (degree + 1) * (degree + 2)
        tlo = tlo * xlo**2 // den
        thi = ceil_div(thi * xhi**2, den)
        if thi <= 2:
            return (lo - thi, hi) if subtract else (lo, hi + thi)
        if subtract:
            lo -= thi
            hi -= tlo
        else:
            lo += tlo
            hi += thi
        degree += 2
        subtract = not subtract


def exp_negative(lo, hi):
    """Enclose exp(-x) by scaling, a positive exponential series and squaring."""
    require(0 <= lo <= hi, "negative or reversed exponent")
    halves = max(0, (hi - 1).bit_length() - BITS)
    xlo = lo >> halves
    xhi = ceil_div(hi, 1 << halves)
    require(xhi <= UNIT, "exponential scaling")
    left = right = tlo = thi = UNIT
    j = 0
    while True:
        j += 1
        tlo = tlo * xlo // (UNIT * j)
        thi = ceil_div(thi * xhi, UNIT * j)
        if thi <= 2:
            # This term and its successors sum to at most twice this term.
            right += 2 * thi
            break
        left += tlo
        right += thi
    lower, upper = UNIT**2 // right, ceil_div(UNIT**2, left)
    for _ in range(halves):
        lower = lower**2 // UNIT
        upper = ceil_div(upper**2, UNIT)
    return lower, upper


def angle_sample(t, pi):
    pl, pu = pi
    xl = pl * t.numerator // t.denominator
    xu = ceil_div(pu * t.numerator, t.denominator)
    sl, su = trig(xl, xu, True)
    cl, cu = trig(xl, xu, False)
    require(sl > 0 and cl > 0, "angle outside certified positive quadrant")
    # pi and sine/cosine bounds are scaled by the same UNIT.
    return exp_negative(pl * cl // su, ceil_div(pu * cu, sl))


def read(name):
    return subprocess.check_output(["git", "show", REVISION + ":" + SHARDS + name], cwd=ROOT)


def archived_bounds():
    manifest = json.loads(read("manifest.json"))
    digest = sha256()
    # Each reduced rational angle needs just the tightest bound on each side.
    bounds = {}
    pairs = set()
    records = 0
    previous = None
    for shard in manifest["shards"]:
        raw = read(shard["file"])
        require(sha256(raw).hexdigest() == shard["gzip_sha256"], "shard digest")
        stream = gzip.decompress(raw)
        digest.update(stream)
        for line in stream.splitlines():
            n, k, j, an, ae, bn, be = map(int, line.split(b","))
            if not (251 <= n < 1000 and 8 <= k and 4*k <= n < 20*k):
                continue
            require(0 <= ae <= BITS and 0 <= be <= BITS, "endpoint precision")
            a, b = an << (BITS-ae), bn << (BITS-be)
            require(0 < a < b < UNIT, "positive ordered endpoints")
            if previous and previous[0] == (n, k):
                require(previous[1]+1 == j and previous[2] < a, "neighboring brackets")
            previous = (n, k), j, b
            lower = bounds.setdefault(Fraction(j, n), [0, UNIT])
            upper = bounds.setdefault(Fraction(j+1, n), [0, UNIT])
            lower[1] = min(lower[1], a)
            upper[0] = max(upper[0], b)
            records += 1
            pairs.add((n, k))
    require(digest.hexdigest() == manifest["stream_sha256"] == STREAM, "archive identity")
    require(records == 540468 and len(pairs) == 82261, "restricted scope")
    return bounds, records, len(pairs)


def main():
    bounds, records, pair_count = archived_bounds()
    a, b = atan_inverse(5)
    c, d = atan_inverse(239)
    pi = 16*a - 4*d, 16*b - 4*c
    for t, (lower, upper) in sorted(bounds.items()):
        yl, yu = angle_sample(t, pi)
        require(lower < yl <= yu < upper, f"angular placement failed at {t}")
    print(f"{records} windows, {pair_count} nonempty pairs, {len(bounds)} distinct angles")
    print(f"Strict placement passed using {BITS}-bit outward-rounded integer arithmetic.")


if __name__ == "__main__":
    main()
