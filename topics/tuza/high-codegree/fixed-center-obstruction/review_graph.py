from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

values = tuple(map(int, Path(sys.argv[1]).read_text().split()))
assert values == (81145, 70414, 0, 495, 14, 2, 4, 24, 1, 254, 7, 0, 0, 17, 16)
missing = {(2, 3), (2, 4), (2, 5), (5, 6)}
old = set(combinations(range(7), 2)) - missing
for center, data in enumerate((values[3:9], values[9:15])):
    size_five = tuple(range(7 + 5 * center, 12 + 5 * center))
    old.update((center, p) for p in size_five)
    old.update(e for i, e in enumerate(combinations(size_five, 2)) if data[0] & (1 << i))
    old.update((b, p) for b, m in enumerate(data[1:], 2) for i, p in enumerate(size_five)
               if m & (1 << i))

def audit(edges, n):
    all_triangles = {v for v in combinations(range(n), 3) if set(combinations(v, 2)) <= edges}
    count = {e: 0 for e in edges}
    for t in all_triangles:
        for e in combinations(t, 2):
            count[e] += 1
    degrees = Counter(v for e in edges for v in e)
    return all_triangles, count, degrees

old_triangles, old_book, old_degrees = audit(old, 17)
expected = [(3,8),(4,9),(5,10),(5,11),(6,7),(6,16),(13,16)]
assert sorted(e for e in old if old_book[e] == 1) == expected
helper = (25,26,24,24,27,28,29)
full = old | {e for base, tip, extra in zip(expected, range(17,24), helper)
              for e in combinations(sorted((*base, tip, extra)), 2)}
triangles, book, degrees = audit(full, 30)
assert len(triangles) == 87 and len(full) == 90 and len(degrees) == 30
assert {e for e in full if e[0] < 2} == {e for e in old if e[0] < 2}
assert {e for e in full if e[1] < 17} == old
assert max(degrees.values()) == 11 and min(book.values()) == 2 and max(book.values()) == 5
assert {e for e in full if e[0] < 2 or book[e] == 5} == {
    e for e in old if e[0] < 2 or old_book[e] == 5}
assert all(sum(e not in old for e in combinations(t, 2)) >= 2 for t in triangles - old_triangles)
def adjacent(a,b):
    return tuple(sorted((a,b))) in full
for edge, count in book.items():
    if count != 5:
        continue
    neighbors = [v for v in range(30) if all(adjacent(v, u) for u in edge)]
    assert sum(e in full for e in combinations(neighbors, 2)) <= 6
largest_triangle_link = 0
for t in triangles:
    neighbors = [v for v in range(30) if all(adjacent(v,u) for u in t)]
    largest_triangle_link = max(largest_triangle_link,len(neighbors))
    assert len(neighbors) <= 4
    if len(neighbors) == 4:
        assert sum(e in full for e in combinations(neighbors,2)) <= 1
assert not any(all(e in full for e in combinations(vertices, 2))
               for t in triangles
               for extra in combinations([v for v in range(t[-1] + 1,30)
                                          if all(adjacent(v,u) for u in t)],3)
               for vertices in [t + extra])
print(f"Old {len(old)} edges, {len(old_triangles)} triangles; full {len(full)} edges, {len(triangles)} triangles")
print(f"Full page histogram: {sorted(Counter(book.values()).items())}")
print(f"Eligible count {sum(e[0]<2 or book[e]==5 for e in full)}; largest triangle link {largest_triangle_link}; no K6")
print(f"New triangle edge counts: {Counter(sum(e not in old for e in combinations(t,2)) for t in triangles-old_triangles)}")

groups = [{5,10,11}] + [set(e) for e in expected if e not in {(5,10),(5,11)}]
smaller = old.copy()
for i, group in enumerate(groups):
    a, b = 17 + 2*i, 18 + 2*i
    smaller.update((v,x) for v in group for x in (a,b))
    smaller.add((a,b))
triangles_s, book_s, degrees_s = audit(smaller, 29)
assert (len(degrees_s), len(smaller), len(triangles_s)) == (29, 88, 86)
assert {e for e in smaller if e[1] < 17} == old
assert max(degrees_s.values()) == 11 and min(book_s.values()) == 2 and max(book_s.values()) == 5
assert {e for e in smaller if e[0] < 2 or book_s[e] == 5} == {
    e for e in old if e[0] < 2 or old_book[e] == 5}
for a,b in smaller:
    if book_s[a,b] != 5:
        continue
    common = [c for c in range(29) if tuple(sorted((a,c))) in smaller and tuple(sorted((b,c))) in smaller]
    assert sum(e in smaller for e in combinations(common,2)) <= 6
for t in triangles_s:
    common = [v for v in range(29) if all(tuple(sorted((v,u))) in smaller for u in t)]
    assert len(common) < 4
assert all(sum(e not in old for e in combinations(t,2)) >= 2 for t in triangles_s-old_triangles)
marked = set(combinations((3,8,19,20),2)) - {(3,8)}
selected = {(3,8),(19,20)}
packed = {(3,19,20)}
assert marked <= smaller and selected <= smaller and packed <= triangles_s
assert set(combinations(next(iter(packed)),2)) <= selected | marked
assert all(not (set(combinations(t,2)) & marked) or (set(combinations(t,2)) & selected)
           for t in triangles_s)
assert len(selected) == 2 * len(packed)
print(f"Smaller {len(degrees_s)} vertices, {len(smaller)} edges, {len(triangles_s)} triangles;"
      f" page histogram {sorted(Counter(book_s.values()).items())}; "
      "unrestricted K4 reduction verified")
