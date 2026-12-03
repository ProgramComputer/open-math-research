"""Check rational two-dimensional occupation floors against the literal archived ranks."""

import argparse
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
import json

from check_phase_entrances import archived_ends, entrance_ok, first_rank
from occupancy_certificate import SCALE, Slab, adaptive_cutoff_regions, certify


# Lower aspect, integer denominator defining the radial load, angular floor.
# The auxiliary eight encodes the radial load as max(6/5,64*lower/denominator).
PHYSICAL = {
    4: [(214, "17/4")],
    5: [(267, "31/8")],
    6: [(256, "13/4"), (320, "15/4")],
    7: [(299, "25/8"), (374, "29/8")],
    8: [(342, "13/4"), (256, "11/4")],
    9: [(384, "13/4"), (288, "11/4"), (480, "15/4")],
    10: [(427, "27/8"), (320, "23/8")],
    11: [(352, "3"), (470, "29/8"), (235, "5/2")],
    12: [(384, "25/8"), (256, "21/8")],
}
DENOMINATOR = 10**7


def slabs():
    for x, floors in PHYSICAL.items():
        cutoff = (251+x)//(x+1)
        for denominator, angle in floors:
            slab = Slab(Q(x), Q(x+1), cutoff, denominator, 8)
            yield {"region": "physical_angle", **certify(slab, Q(angle))}


@cache
def sine_numerator(n, rank):
    p, d = 3141592*rank, 1000000*n
    den = 5040*d**7
    num = 5040*p*d**6 - 840*p**3*d**4 + 42*p**5*d**2 - p**7
    v = DENOMINATOR*num//den
    if v <= 0 or not entrance_ok(n, DENOMINATOR, rank, v):
        raise ValueError(f"Failed entrance sine check at {(n, rank)}")
    return v


def accepts(load, angle, n, k, rank):
    v = sine_numerator(n, rank)
    return (load.numerator*DENOMINATOR**2 <= load.denominator*n*v*v
            and angle.numerator*DENOMINATOR <= angle.denominator*k*v)


def entrances(rows):
    adaptive = [s for _, s in adaptive_cutoff_regions()]
    covers = {x: [] for x in PHYSICAL}
    for index, row in enumerate(rows, 169):
        x = int(Q(row["lower_aspect"]))
        covers[x].append((index, row["min_cutoff"], Q(row["load_floor"]), Q(row["k_sin_floor"])))
    for n in range(251, 1000):
        first = first_rank(n)
        for k in range(n//13 + 1, n//4 + 1):
            x = n//k
            if any(s.min_cutoff <= k and s.lower*k <= n <= s.upper*k for s in adaptive):
                continue
            old = first
            while not entrance_ok(n, k, old, 7 if n < 7*k else 5):
                old += 1
            witness = next(((j,index) for j in range(first,old+1) for index,K,load,angle in covers[x]
                            if K <= k and accepts(load,angle,n,k,j)), None)
            if witness is None:
                raise ValueError(f"No physical entrance through the archived entrance for {(n,k)}")
            entrance,index = witness
            yield n, k, first, old, entrance, sine_numerator(n,entrance), index


def audit(rows):
    ends, ledger_sha = archived_ends()
    pairs = immediate = physical_windows = original_windows = 0
    digest = sha256()
    witnesses = sha256()
    for n, k, first, old, entrance, v, index in entrances(rows):
        if old > ends.get((n, k), first):
            raise ValueError(f"Missing original lower phase ranks for {(n, k)}")
        pairs += 1
        immediate += entrance == first
        physical_windows += entrance - first
        original_windows += old - first
        digest.update(f"{n},{k},{first},{old},{entrance}\n".encode("ascii"))
        witnesses.update(f"{n},{k},{entrance},{v},{index}\n".encode("ascii"))
    return dict(pairs=pairs, entrance_at_first_rank=immediate, required_lower_ranks=physical_windows,
                original_lower_ranks=original_windows, saved_lower_ranks=original_windows-physical_windows,
                ledger_sha256=ledger_sha, pair_entrances_sha256=digest.hexdigest(), witnesses_sha256=witnesses.hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--slabs", action="store_true", help="emit the 18 exact scalar certificates")
    args = parser.parse_args()
    table = list(slabs())
    print(json.dumps({"scale": SCALE, "slabs": table} if args.slabs else audit(table), indent=2))
