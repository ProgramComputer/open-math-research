"""Replay a cover by packing and transversal witnesses using Python 3.10 or newer."""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path


DIRECTORY = Path(__file__).resolve().parent
PIVOT = 2


def edges(vertices):
    return set(combinations(sorted(vertices), 2))


def template(extra_count):
    fixed = edges(range(7)) - {(2, 3), (2, 4), (2, 5), (5, 6)}
    sites = [(495, [14, 2, 4, 24, 1]), (254, [7, 0, 0, 17, 16])]
    for center, (private_mask, parent_masks) in enumerate(sites):
        private = range(7 + 5 * center, 12 + 5 * center)
        fixed.update((center, a) for a in private)
        fixed.update(e for i, e in enumerate(combinations(private, 2)) if private_mask >> i & 1)
        for tip, mask in enumerate(parent_masks, start=2):
            fixed.update((tip, a) for i, a in enumerate(private) if mask >> i & 1)

    old_neighbors = sorted(b if a == PIVOT else a for a, b in fixed if PIVOT in (a, b))
    extra = list(range(17, 17 + extra_count))
    fixed.update((PIVOT, a) for a in extra)
    # All three center neighborhoods are now specified. The only undetermined
    # edges of their induced links are inside the link of the pivot.
    left = [v for v in old_neighbors if 7 <= v <= 11]
    right = [v for v in old_neighbors if 12 <= v <= 16]
    optional = set(product(left, right)) | edges(extra)
    optional.update((u, v) for u in old_neighbors if u > 1 for v in extra)
    return fixed, sorted(optional), old_neighbors + extra


def certificate_conditions(record, fixed, positions, possible_triangles):
    selection_list = [tuple(e) for e in record['selected']]
    selected = set(selection_list)
    packing = [tuple(t) for t in record['packing']]
    if len(selected) != len(selection_list) or len(selected) > 2 * len(packing):
        raise ValueError('invalid selection or budget')
    used = set()
    for t in packing:
        if t != tuple(sorted(set(t))) or len(t) != 3 or not edges(t).isdisjoint(used):
            raise ValueError('invalid triangle packing')
        used.update(edges(t))
    marks = used - selected
    if not marks or any(min(e) > 2 for e in marks):
        raise ValueError('mark outside the three stars')
    required = (selected | used) - fixed
    if not required <= positions.keys():
        raise ValueError('witness requires an unavailable edge')
    forbidden = set()
    for triangle in possible_triangles:
        if marks.isdisjoint(triangle) or selected.intersection(triangle):
            continue
        undecided = triangle - fixed
        if len(undecided) != 1:
            raise ValueError('uncovered triangle without exactly one optional edge')
        forbidden.update(undecided)
    if required & forbidden:
        raise ValueError('inconsistent witness')
    return (sum(1 << positions[e] for e in required),
            sum(1 << positions[e] for e in forbidden))


def submasks(mask):
    part = mask
    while True:
        yield part
        if part == 0:
            return
        part = (part - 1) & mask


def verify(extra_count):
    fixed, optional, neighbors = template(extra_count)
    positions = {e: i for i, e in enumerate(optional)}
    upper = fixed | set(optional)
    triangles = [edges(t) for t in combinations(range(17 + extra_count), 3) if edges(t) <= upper]
    boxes = set()
    path = DIRECTORY / f'packings-{extra_count}.jsonl'
    for n, line in enumerate(path.read_text().splitlines(), start=1):
        try:
            boxes.add(certificate_conditions(json.loads(line), fixed, positions, triangles))
        except ValueError as error:
            raise ValueError(f'{path.name}, line {n}: {error}') from error

    total = covered_domain(fixed, optional, neighbors, boxes)
    print(f'{extra_count} additional neighbors: {total:,} labelled assignments, '
          f'{len(boxes):,} distinct certificates, all covered')
    return total


def covered_domain(fixed, optional, neighbors, boxes):
    positions = {e: i for i, e in enumerate(optional)}
    # For each assignment of the high bits, a Python integer has one bit per
    # assignment of the low bits. The two dimensions index every labelled graph.
    nlow = min(12, len(optional))
    low_mask = (1 << nlow) - 1
    high_mask = (1 << (len(optional) - nlow)) - 1
    all_low = (1 << (low_mask + 1)) - 1

    @lru_cache(maxsize=None)
    def assignments(ones, zeros):
        return sum(1 << (ones | free) for free in submasks(low_mask & ~(ones | zeros)))

    covered = [0] * (high_mask + 1)
    for ones, zeros in boxes:
        low = assignments(ones & low_mask, zeros & low_mask)
        yes, no = ones >> nlow, zeros >> nlow
        for free in submasks(high_mask & ~(yes | no)):
            covered[yes | free] |= low

    link = edges(neighbors)
    degree_tests = []
    for u in neighbors:
        base = sum(u in e for e in fixed & link)
        incident = sum(1 << positions[e] for e in set(optional) & link if u in e)
        low_incidences = [base + (mask & incident).bit_count() for mask in range(low_mask + 1)]
        high_incidences = incident >> nlow
        valid = [
            sum(1 << mask for mask, d in enumerate(low_incidences) if 2 <= d + d_high <= 5)
            for d_high in range(high_incidences.bit_count() + 1)
        ]
        degree_tests.append((high_incidences, valid))

    total = 0
    for high, hit in enumerate(covered):
        allowed = all_low
        for incident, valid in degree_tests:
            allowed &= valid[(high & incident).bit_count()]
        if allowed & ~hit:
            missing = allowed & ~hit
            low = (missing & -missing).bit_length() - 1
            raise ValueError(f'uncovered graph with mask {(high << nlow) | low}')
        total += allowed.bit_count()
    return total


if __name__ == '__main__':
    print(f'Total: {sum(verify(k) for k in range(3)):,}')
