"""Independent check by explicit binary cycles. Run with Python 3.10 or later."""
from functools import cache
from itertools import combinations, product


if not __debug__:
    raise SystemExit("Run without -O so all checks execute.")


# A vertex set uses 13 bits. An edge is the mask of its two endpoints.
# An edge set uses 26 bits indexed by the list E.
V = (1 << 13) - 1
E = [(1 << i) | (1 << ((i + d) % 13)) for d in (1, 5) for i in range(13)]
assert len(set(E)) == len(E) == 26
ALL = (1 << len(E)) - 1


def bits(x):
    """Yield singleton masks summing to x."""
    while x:
        yield x & -x
        x &= x - 1


def ends(edge_bit):
    return E[edge_bit.bit_length() - 1]


def adjacency(vertices, edges):
    neighbors = {x: 0 for x in bits(vertices)}
    for b in bits(edges):
        x, y = bits(ends(b))
        neighbors[x] |= y
        neighbors[y] |= x
    return neighbors


Z = adjacency(V, ALL)
assert all(ns.bit_count() == 4 for ns in Z.values())
assert all(Z[x] & Z[y] == 0 for x, y in map(bits, E))


def matchings(vertices, picked=0):
    """Skip the least remaining vertex, or match it to one available neighbor."""
    if not vertices:
        yield picked
        return
    u = vertices & -vertices
    yield from matchings(vertices ^ u, picked)
    for w in bits(Z[u] & vertices):
        e = 1 << E.index(u | w)
        yield from matchings(vertices ^ u ^ w, picked | e)


faces = [[] for _ in range(7)]
for f in matchings(V):
    faces[f.bit_count()].append(f)
counts = [len(row) for row in faces]
assert counts == [1, 26, 247, 1066, 2106, 1664, 351]
assert all(len(set(row)) == len(row) for row in faces)
print("Matching counts", counts)


# Check all possible obstructions inside Z, without using a classification
# theorem. A vertex cover is the complement of an independent set.
def parameters(vertices, edges):
    neighbors = adjacency(vertices, edges)

    @cache
    def alpha(X):
        if not X:
            return 0
        x = X & -X
        rest = X ^ x
        return max(alpha(rest), 1 + alpha(rest & ~neighbors[x]))

    a = alpha(vertices)
    # An independent set enlarged by deleting xy must contain both x and y.
    for b in bits(edges):
        x, y = bits(ends(b))
        rest = vertices & ~(x | y | neighbors[x] | neighbors[y])
        if 2 + alpha(rest) <= a:
            return vertices.bit_count() - a, False
    return vertices.bit_count() - a, True


def high_degree_subgraphs():
    for W in range(1, V + 1):
        induced = sum(b for b in bits(ALL) if ends(b) & ~W == 0)
        adj = adjacency(W, induced)
        if any(ns.bit_count() < 3 for ns in adj.values()):
            continue
        # Only vertices of induced degree four may lose an edge. No
        # vertex may lose two. Hence all further deletions form a matching.
        eligible = sum(x for x in adj if adj[x].bit_count() == 4)
        for lost in matchings(eligible):
            yield W, induced ^ lost


tested, possible = 0, []
for vertices, edges in high_degree_subgraphs():
    tested += 1
    cover, critical = parameters(vertices, edges)
    if critical and cover % 2:
        possible.append((vertices, edges, cover))
assert possible == [(V, ALL, 9)]
assert all(parameters(V, ALL ^ b)[0] == 8 for b in bits(ALL))
print("Subgraphs of minimum degree at least three", tested)
print("Only Z is edge-critical with odd cover number among these")


# A chain uses one bit per matching of a given size. Eliminate columns of
# each boundary using the lowest active coordinate. Retain the full image
# of the degree-five boundary for testing cycles in degree four.
coordinate = [{f: 1 << j for j, f in enumerate(row)} for row in faces]


def boundary(k, chain):
    result = 0
    for term in bits(chain):
        face = faces[k][term.bit_length() - 1]
        for e in bits(face):
            result ^= coordinate[k - 1][face ^ e]
    return result


def residue(chain, basis):
    while chain:
        pivot = chain & -chain
        if pivot not in basis:
            break
        chain ^= basis[pivot]
    return chain


def image(k):
    basis = {}
    for term in coordinate[k].values():
        column = boundary(k, term)
        if k >= 2:
            assert boundary(k - 1, column) == 0
        r = residue(column, basis)
        if r:
            basis[r & -r] = r
    return basis


images = [{}] + [image(k) for k in range(1, 7)] + [{}]
ranks = [len(space) for space in images]
dimensions = [n - ranks[k] - ranks[k + 1] for k, n in enumerate(counts)]
assert ranks[1:-1] == [1, 25, 222, 844, 1261, 351]
assert dimensions == [0, 0, 0, 0, 1, 52, 0]
print("Boundary ranks in sizes 1 through 6", ranks[1:-1])
print("Homology dimensions in sizes 0 through 6", dimensions)


# A path is two incident edges. Four vertex-disjoint paths supply 16
# four-matchings, one edge per path. Each boundary term occurs twice.
paths = [(ends(i) | ends(j), (i, j)) for i, j in combinations(bits(ALL), 2)
         if ends(i) & ends(j)]


def path_families(start=0, used=0, pairs=()):
    if len(pairs) == 4:
        yield pairs
        return
    for j in range(start, len(paths)):
        vertices, pair = paths[j]
        if not vertices & used:
            yield from path_families(j + 1, used | vertices, pairs + (pair,))


supports = set()
tested = 0
for pairs in path_families():
    tested += 1
    cycle = 0
    for choice in product(*pairs):
        cycle ^= coordinate[4][sum(choice)]
    assert cycle.bit_count() == 16 and boundary(4, cycle) == 0
    if residue(cycle, images[5]):
        supports.add(sum(sum(pair) for pair in pairs))
assert tested == 2691 and len(supports) == 2067
print("Path families", tested, "with nonbounding cycles", len(supports))

covered = 0
for deletion in combinations(bits(ALL), 5):
    D = sum(deletion)
    assert any(D & support == 0 for support in supports)
    covered += 1
assert covered == 65780
print("Five-edge deletions with a surviving witness", covered)

# With six other edges incident to 2 or 10 deleted, {2,10} is an
# isolated edge. It supplies a cone point in the matching complex.
uv = (1 << 2) | (1 << 10)
D = sum(b for b in bits(ALL) if ends(b) & uv and ends(b) != uv)
assert sorted(tuple(i for i in range(13) if ends(b) & (1 << i))
              for b in bits(D)) == [(1, 2), (2, 3), (2, 7), (5, 10),
                                    (9, 10), (10, 11)]
assert [ends(b) for b in bits(ALL ^ D) if ends(b) & uv] == [uv]
assert parameters(V, ALL ^ D)[0] == 8
print("Six-edge deletion has a cone point and cover number eight")
