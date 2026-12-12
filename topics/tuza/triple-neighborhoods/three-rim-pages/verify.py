"""Reconstruct the three minimal local graphs and check their ambient reductions."""
from itertools import combinations, permutations, product
from pathlib import Path
import json


def edge(a, b):
    return tuple(sorted((a, b)))


def boundary(vertices):
    return set(combinations(sorted(vertices), 2))


def local_edges(word):
    # Hub 0, rim 1--2--3--4--1, independent common triple 9,10,11.
    # The three second pages lie on 2--3, 3--4, and 4--1, in this order.
    rim = [(1, 2), (2, 3), (3, 4), (1, 4)]
    edges = set(rim) | {edge(0, v) for v in range(1, 5)}
    for (i, j), letter in zip(rim[1:], word):
        page = 5 + 'abc'.index(letter)
        edges.update((edge(i, page), edge(j, page)))
    supports = set().union(*edges)
    edges.update(edge(v, b) for v in supports for b in (9, 10, 11))
    return edges


def canonical(word):
    return min(''.join(dict(zip('abc', p))[c] for c in w)
               for w in (word, word[::-1]) for p in permutations('abc'))


def require(test, message):
    if not test:
        raise ValueError(message)


def main():
    words = {canonical(''.join(v)) for v in product('abc', repeat=3)}
    require(words == {'aaa', 'aab', 'aba', 'abc'}, 'incomplete equality types')
    certs = json.loads(Path(__file__).with_name('certificates.json').read_text())
    require(set(certs) == words - {'aba'}, 'wrong certificate types')
    for word in sorted(words):
        edges = local_edges(word)
        vertices = set().union(*edges)
        triangles = [boundary(t) for t in combinations(sorted(vertices), 3) if boundary(t) <= edges]
        if word == 'aba':
            require(sum((3, 4) in t for t in triangles) >= 6, 'missing sixth triangle')
            print(f'{word}: the middle rim edge lies in at least six triangles')
            continue
        packing = [tuple(t) for t in certs[word]['packing']]
        cover = set(map(tuple, certs[word]['cover']))
        used = set()
        for t in packing:
            require(len(set(t)) == 3 and len(t) == 3, 'invalid packed triangle')
            b = boundary(t)
            require(b <= edges and b.isdisjoint(used), 'packing edge or disjointness failure')
            used.update(b)
        marks = used - cover
        require(marks and cover <= edges and len(cover) <= 2 * len(packing), 'budget or selected edge failure')
        for mark in marks:
            pages = [t for t in triangles if mark in t]
            require(len(pages) == 5, 'marked edge has fewer or more than five forced pages')
            require(all(t & cover for t in pages), 'unhit triangle at a marked edge')
        print(f'{word}: {len(packing)} packed, {len(cover)} selected, {len(marks)} saturated marks')


if __name__ == '__main__':
    main()
