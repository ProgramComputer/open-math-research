"""Check an obstruction to the unrestricted incidence matching bound."""
from itertools import combinations
from functools import lru_cache


def edges(vertices):
    return frozenset("".join(e) for e in combinations(sorted(vertices), 2))


def triangles(graph):
    return frozenset("".join(t) for t in combinations(sorted(set("".join(graph))), 3)
                     if edges(t) <= graph)


def maximum(graph):
    faces = sorted(triangles(graph))
    compatible = [sum(1 << j for j, other in enumerate(faces)
                      if not (edges(face) & edges(other))) for face in faces]

    @lru_cache(None)
    def go(live):
        if not live:
            return ()
        i = min((k for k in range(len(faces)) if live >> k & 1),
                key=lambda k: (compatible[k] & live).bit_count())
        return max((faces[i],) + go(live & compatible[i]), go(live ^ (1 << i)), key=len)

    return go((1 << len(faces)) - 1)


def check():
    owners = ["adT", "beT", "cfT", "aeR", "bfY", "cdZ", "agS", "bhL", "ciN"]
    packed = frozenset().union(*(edges(t) for t in owners))
    assert len(packed) == 3 * len(owners)
    heads = set("abcdefghi")
    match = {"TW", "PS", "LQ", "KN"}
    ordinary = {"RS", "LY", "NZ"}
    free = {"Wb", "Wd", "Pg", "Qh", "Ki"}
    old = packed | match | ordinary | free
    no_match = old - match
    augmented = no_match | {a + "x" for a in heads}
    graph = augmented | match
    assert not triangles({e for e in old if set(e) <= heads})
    assert not any(set(e) <= set("abc") for e in old)
    for name, test in [("F", old), ("F-M", no_match), ("K", augmented), ("G", graph)]:
        witness = maximum(test)
        print(name, len(triangles(test)), len(witness), *witness)
        if name != "G":
            assert len(witness) == len(owners)
    contacts = {t for t in triangles(old) if len(set(t) & heads) == 1}
    assert contacts == {"RSa", "LYb", "NZc", "TWb", "TWd", "PSg", "LQh", "KNi"}
    assert {t for t in triangles(old) if len(set(t) & heads) == 2} == {
        "".join(sorted(t)) for t in owners + ["aeT", "bfT", "cdT"]}
    # Check distinct actual endpoints for the chosen ten incidences.
    incidence = [("a", "RS"), ("b", "LY"), ("c", "NZ"), ("Ta", "ae"),
                 ("Tb", "bf"), ("Tc", "cd"), ("fresh-d", "TW"),
                 ("fresh-g", "PS"), ("fresh-h", "LQ"), ("fresh-i", "KN")]
    assert len(incidence) == len({a for a, _ in incidence}) == len({b for _, b in incidence})
    for left, right in incidence:
        if left.startswith("fresh-"):
            left = left[-1]
            assert left not in "abc"
        assert "".join(sorted(set(left + right))) in triangles(old)
    print("incidence matching", len(incidence))
    # Buying all bases, all ordinary labels and all matching labels suffices.
    small_cover = {e for e in packed if set(e) <= heads} | ordinary | match
    assert all(edges(t) & small_cover for t in triangles(graph))
    print("cover", len(small_cover), *sorted(small_cover))


if __name__ == "__main__":
    check()
