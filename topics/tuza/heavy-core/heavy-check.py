"""Check every compressed link required by the heavy-edge core theorem."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product


def pairs(vertices):
    return tuple(combinations(sorted(vertices), 2))


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def forest_representatives(n):
    # A single representative of each unlabelled forest is sufficient.
    # The marked triples, four-sets, parities and direct links are assigned later.
    seen = set()
    for graph in subsets(pairs(range(n))):
        if not 1 <= len(graph) < n or graph in seen:
            continue
        labels = list(range(n))
        for u, v in graph:
            a, b = labels[u], labels[v]
            if a == b:
                break
            labels = [a if x == b else x for x in labels]
        else:
            for p in permutations(range(n)):
                image = tuple(sorted(tuple(sorted((p[u], p[v]))) for u, v in graph))
                seen.add(image)
            yield graph


def centers(n):
    """Possible D-neighbor lists and the required ordinary adjacencies."""
    yield (), frozenset()
    for s in (3, 4):
        for a in combinations(range(n), s):
            complete = frozenset(pairs(a))
            yield (a,), complete
            if s == 4:
                for e in complete:
                    yield (a,), complete - {e}
    for a, b in combinations(combinations(range(n), 3), 2):
        if len(set(a) & set(b)) <= 1:
            yield (a, b), frozenset(pairs(a) + pairs(b))


def options(paths, parities):
    choices = []
    for (u, v), odd in zip(paths, parities):
        choices.append(((), (u, v)) if odd else ((u,), (v,)))
    for endpoints in product(*choices):
        used = [x for group in endpoints for x in group]
        if len(set(used)) != len(used):
            continue
        required = set()
        for e, group in zip(paths, endpoints):
            required.update(set(e) - set(group))
        yield frozenset(used), frozenset(required)


def omission_bound(size, forbidden):
    # Need at most two omissions. A triangle-free graph on >= 3 vertices
    # has a nonedge. Among >= 4 vertices there are >= 2 nonedges.
    if size >= 3 + forbidden:
        return 2
    return int(size > 0)


@lru_cache(None)
def matching(vertices, edges):
    if len(vertices) <= 1:
        return 0
    v = min(vertices)
    rest = vertices - {v}
    best = matching(rest, edges)
    for w in rest:
        if (v, w) in edges:
            best = max(best, 1 + matching(rest - {w}, edges))
    return best


def success(n, paths, choices, groups, direct):
    # Use the first D-neighbor as a second center, whenever there is one.
    second = int(bool(groups))
    size = n + max(0, len(groups) - 1)
    vertices = frozenset(range(size))
    available_edges = direct
    if len(groups) == 2:
        available_edges |= frozenset((u, n) for u in groups[1])
    for used, required in choices:
        free = vertices - used
        discount = omission_bound(size - len(required), second)
        for x in (groups[0] if groups else (None,)):
            if x in used:
                continue
            if groups and len(groups[0]) == 4:
                choices_yz = [e for e in pairs(set(groups[0]) - {x}) if e in direct]
            else:
                # For a triple use the fourth vertex outside the link.
                choices_yz = [None]
            for yz in choices_yz:
                m = matching(free - {x}, available_edges - {yz})
                if len(paths) + m + discount + second >= size:
                    return True
    return False


def main():
    counts = Counter()
    failures = Counter()
    for n in range(2, 6):
        all_pairs = pairs(range(n))
        for paths in forest_representatives(n):
            counts[n, 'forests'] += 1
            parities = [(bits, tuple(options(paths, bits)))
                        for bits in product((0, 1), repeat=len(paths))]
            for groups, required in centers(n):
                for more in subsets(tuple(e for e in all_pairs if e not in required)):
                    direct = required | frozenset(more)
                    degree = Counter(v for e in (*paths, *direct, *groups) for v in e)
                    if any(degree[v] < 3 for v in range(n)):
                        continue
                    for bits, choices in parities:
                        counts[n, len(groups)] += 1
                        if not success(n, paths, choices, groups, direct):
                            failures[n, len(groups)] += 1
                            if sum(failures.values()) <= 3:
                                print('uncovered', n, paths, bits, groups, sorted(direct))
    for n in range(2, 6):
        print(n, 'terminals,', counts[n, 'forests'], 'forests, cases by D-count',
              *(counts[n, d] for d in range(3)))
    print('uncovered', sum(failures.values()))
    assert not failures
    print('PASS')


if __name__ == '__main__':
    main()
