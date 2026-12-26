"""Direct checks of two families and a mixed example. Python 3.10+."""

from functools import lru_cache
from itertools import combinations


def edge(a, b):
    assert a != b
    return tuple(sorted((a, b)))


def clique(points):
    return frozenset(edge(a, b) for a, b in combinations(points, 2))


def triangles(graph):
    adjacency = {}
    for x, y in graph:
        adjacency.setdefault(x, set()).add(y)
        adjacency.setdefault(y, set()).add(x)
    return {clique((x, y, z)) for x, y in graph
            for z in adjacency[x] & adjacency[y] if y < z}


def packing(faces):
    fs = sorted(faces, key=lambda f: sorted(f))
    blocked = [sum(1 << j for j, t in enumerate(fs) if f & t) for f in fs]

    @lru_cache(None)
    def search(bits):
        if not bits:
            return 0
        i = bits.bit_length() - 1
        return max(search(bits ^ (1 << i)), 1 + search(bits & ~blocked[i]))

    return search((1 << len(fs)) - 1)


class Network:
    def __init__(self):
        self.rows = []
        self.graph = set()
        self.bases = set()
        self.packed = set()
        self.legs = set()
        self.anchors = set()
        self.targets = set()

    def append(self, left, right, apex, options):
        # The anchor joins the given endpoint to the new tip.
        base = edge(left, right)
        self.bases.add(base)
        own = clique((left, right, apex))
        assert not own & self.packed
        assert not own & (self.targets | self.anchors)
        self.graph.update(own)
        moves = []
        for tip, endpoint in options:
            assert endpoint in base
            face = clique((left, right, tip))
            anchor = edge(endpoint, tip)
            target, = face - {anchor, base}
            assert anchor not in self.packed | self.targets | self.anchors
            assert target not in self.anchors
            assert target not in self.packed or target in self.legs
            assert not (face & own) - {base}
            self.anchors.add(anchor)
            self.targets.add(target)
            self.graph.update(face)
            moves.append((face, target))
        assert len(moves) >= 3
        assert len({t for f, t in moves}) == len(moves)
        self.packed.update(own)
        self.legs.update(own - {base})
        self.rows.append((own, moves))

    def release(self, requested):
        live = set(requested)
        final = set()
        moved = 0
        for own, options in reversed(self.rows):
            if live & own:
                live -= own
                choice, target = next((f, t) for f, t in options if not live & f)
                live.add(target)
                moved += 1
            else:
                choice = own
            assert len(live) <= len(requested)
            assert not final & choice
            final.update(choice)
        assert not final & set(requested)
        assert len(final) == len(self.packed)
        return moved


def two_centers(width, depth, exhaustive):
    net = Network()
    previous = {}
    for center in "uv":
        previous[center] = [f"{center}x{j}" for j in range(3)]
        for level in range(depth + 1):
            tips = previous[center]
            previous[center] = []
            for i in range(width):
                apex = f"{center}a{level}.{i}"
                leaf = f"{center}b{level}.{i}"
                net.append(center, leaf, apex, [(t, leaf) for t in tips])
                previous[center].append(apex)
    net.append("u", "v", "z", [(t, "v") for t in previous["u"]]
               + [(t, "u") for t in previous["v"]])
    fs = triangles(net.graph)
    assert all(len(t & net.bases) == 1 for t in fs)
    assert len(fs) == sum(1 + len(options) for _, options in net.rows)
    paged = {next(iter(t & net.packed)) for t in fs if len(t & net.packed) == 1}
    assert len(paged) == 2 * width and paged <= net.bases
    assert len(net.rows) == 2 * width * (depth + 1) + 1
    tested = 0
    if exhaustive:
        available = sorted(net.graph - net.bases)
        for d in range(4):
            for req in combinations(available, d):
                net.release(req)
                tested += 1
    moved = net.release([edge("u", "z")])
    assert moved == depth + 2
    print("width", width, "depth", depth, "owners", len(net.rows),
          "pageless", len(net.rows) - len(paged), "triangles", len(fs),
          "tests", tested, "last leg moves", moved)


def sharp():
    apexes = "abc"
    owner_edges, graph = set(), set()
    for i, r in enumerate(apexes):
        b = f"b{i}"
        owner_edges.update(clique((r, "p", b)))
        for x in "xy":
            graph.update(clique((x, "p", b)))
    graph.update(owner_edges)
    req = [edge("p", r) for r in apexes]
    values = [packing(triangles(graph - set(s))) for d in range(4) for s in combinations(req, d)]
    assert values == [3] * 7 + [2]
    print("two routes, packing after deletions", values)


def mixed():
    net = Network()
    net.append("a", "c", "b", [(tip, "c") for tip in "xyz"])
    owners = ["abc", "aij", "bik", "jtp", "kup", "atm", "buo"]
    units = ["jtpq", "kupq", "atmn", "buol"]
    cliques = units + ["aijt", "biku"]
    graph = net.graph.union(*(clique(s) for s in cliques))
    packed = set().union(*(clique(o) for o in owners))
    assert len(packed) == 21 and packed <= graph
    fs = triangles(graph)
    predicted = triangles(net.graph) | {clique("abi")}
    for s in cliques:
        predicted.update(triangles(clique(s)))
    assert fs == predicted
    vertices = sorted(set().union(*graph))
    fours = {clique(t) for t in combinations(vertices, 4) if clique(t) <= graph}
    assert fours == {clique(s) for s in cliques}
    assert all(len(f & g) <= 1 for f, g in combinations(fours, 2))
    assert {f for f in fours if len(f & packed) == 3} == {clique(s) for s in units}
    assert not (net.anchors | net.targets) & set().union(*(clique(s) for s in cliques))
    assert packing(fs) == len(owners)
    assert edge("j", "t") in packed and edge("k", "u") in packed
    assert edge("a", "t") in packed and edge("b", "u") in packed
    print("mixed vertices", len(vertices), "edges", len(graph),
          "triangles", len(fs), "packing", len(owners), "h", 1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    sharp()
    two_centers(4, 1, True)
    two_centers(7, 5, False)
    two_centers(4, 200, False)
    mixed()
