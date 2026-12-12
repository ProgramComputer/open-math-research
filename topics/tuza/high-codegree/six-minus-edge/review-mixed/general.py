"""Check explicit core literals under topology automorphisms and all product steps."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from coordinates import degrees


def read(path):
    return [line.split() for line in path.read_text().splitlines() if line.strip()]


def edge(a, b):
    return tuple(sorted((a, b)))


def triangle_edges(t):
    return frozenset(edge(a, b) for a, b in combinations(t, 2))


def project(es, ports):
    return sum(1 << i for i, e in enumerate(ports) if e in es)


all_pairs = list(combinations(range(4), 2))
core = list(combinations(range(6), 2))[:-1]
core_tris = [
    triangle_edges(t)
    for t in combinations(range(6), 3)
    if triangle_edges(t) <= set(core)
]


def unpack(n, arr):
    assert 0 <= n < 1 << len(arr)
    return {e for i, e in enumerate(arr) if n & (1 << i)}


def topology(mask):
    present = unpack(mask, all_pairs)
    return [
        q
        for q in permutations(range(4))
        if {edge(q[a], q[b]) for a, b in present} == present
    ]


@cache
def core_packing(used):
    if not used:
        return []
    for t in core_tris:
        if t <= used and (v := core_packing(used - t)) is not None:
            return [t] + v


class Domain:
    def __init__(self, s, states, prices, globalmax):
        self.s = s
        self.states = dict(tuple(map(int, r)) for r in read(states))
        columns = sorted(self.states)
        env = {}
        for row in read(prices):
            r = list(map(int, row))
            key = tuple(r[:7])
            data = r[7:]
            assert len(columns) == len(data)
            cost = dict(zip(columns, data))
            for i in range(2):
                contacts = key[i] + key[2]
                cost[2016 + i] = -contacts
                cost[2018 + i] = int(contacts != 0)
            assert key not in env
            env[key] = cost
        self.envelopes = env
        self.maxkeys = [tuple(map(int, r)) for r in read(globalmax)]
        self.maxcost = [env[k] for k in self.maxkeys]

    def dominate(self, used):
        # Only the columns in this certificate influence its use of dominance.
        for key, vec in self.envelopes.items():
            if not any(all(row[c] >= vec[c] for c in used) for row in self.maxcost):
                return key
        return None


def literal(shape, args, dom):
    cost, *cols = args[0:5]
    x, p, a = args[5:8]
    purchases = args[8:12]
    order = args[12:16]
    perm = args[16:20]
    autos = topology(shape)
    assert (
        len(args) == 20
        and tuple(order) in autos
        and tuple(perm) in autos
        and a & ~shape == 0
    )
    X = unpack(x, core)
    ed = set(core)
    ports = []
    for i in range(4):
        q = [
            edge(i, 6 + j)
            for j, ends in enumerate(all_pairs)
            if i in ends and shape & (1 << j)
        ]
        ed.update(q)
        X.update(unpack(purchases[i], q))
        ports.append([edge(i, 4), edge(i, 5), *q])
    P = core_packing(frozenset(unpack(p, core)))
    assert P is not None
    P = P + [
        triangle_edges((*ends, 6 + j))
        for j, ends in enumerate(all_pairs)
        if a & (1 << j)
    ]
    T = [u for t in combinations(range(12), 3) if (u := triangle_edges(t)) <= ed]
    assert len(T) == 16 + shape.bit_count()
    used = set().union(*P)
    misses = set().union(*(t for t in T if t.isdisjoint(X)))
    assert (X or P) and len(used) == 3 * len(P) and not (used & misses)
    assert cost == len(X) - 2 * len(P)
    for n, i in enumerate(order):
        target = perm[n]
        col = cols[target]
        opts = []
        for q in permutations(ports[i][2:]):
            turn = ports[i][:2] + list(q)
            opts.append(
                (project(used, turn) << 10)
                | (project(used | misses, turn) << 5)
                | project(X, turn)
            )
        assert min(opts) == dom[len(ports[i]) - 2].states[col]
    return x, p, a, tuple(purchases)


def proof(dir, shape, dom):
    autos = topology(shape)
    deg = degrees(shape)

    def canon(t):
        return min(tuple(t[i] for i in q) for q in autos)

    groups = {}
    reverse = {}
    groupdegree = {}
    offset = {}
    start = {}
    num = 0
    for s in deg:
        if s in offset:
            continue
        offset[s] = num
        num += len(dom[s].maxkeys)
    for row in read(dir / "groups.tsv"):
        grp, s, n, *entries = map(int, row)
        a = offset[s]
        data = frozenset(i - a for i in entries)
        assert grp not in groups and (s, data) not in reverse
        assert (
            data
            and n == len(data) == len(entries)
            and all(0 <= i < len(dom[s].maxkeys) for i in data)
        )
        groupdegree[grp] = s
        groups[grp] = data
        reverse[s, data] = grp
        if len(data) == len(dom[s].maxkeys):
            start[s] = grp
    nodes = {}
    cols_used = defaultdict(set)
    for row in read(dir / "nodes.tsv"):
        q = tuple(map(int, row[:4]))
        assert q == canon(q) and q not in nodes
        assert all(groupdegree[g] == s for g, s in zip(q, deg))
        nodes[q] = row[4:]
        if row[4] in ("L", "S"):
            for s, c in zip(deg, map(int, row[6:10])):
                cols_used[s].add(c)
    for s in set(deg):
        issue = dom[s].dominate(cols_used[s])
        if issue is not None:
            raise ValueError(
                f"shape {shape} degree {s} uncovered original envelope {issue}"
            )
    seen = set()
    stats = Counter()
    recipes = set()

    @cache
    def split(g, c):
        r = defaultdict(set)
        s = groupdegree[g]
        for i in groups[g]:
            r[dom[s].maxcost[i][c]].add(i)
        return {val: frozenset(z) for val, z in r.items()}

    def visit(q, old=None):
        vol = 1
        for g in q:
            vol *= len(groups[g])
        if old is not None:
            assert vol < old
        if q in seen:
            return
        seen.add(q)
        record = nodes[q]
        k = record[0]
        stats[k] += 1
        if k == "G":
            return
        if k == "H":
            a, l, r = map(int, record[1:])
            assert (
                0 <= a < 4
                and groups[l].isdisjoint(groups[r])
                and groups[l] | groups[r] == groups[q[a]]
            )
            assert groupdegree[l] == groupdegree[r] == deg[a]
            for v in (l, r):
                t = list(q)
                t[a] = v
                visit(canon(t), vol)
            return
        assert k in ("L", "S")
        charge, *columns = map(int, record[1:6])
        if record[6] == "R":
            resource = int(record[7])
            assert (
                len(record) == 8
                and 0 <= resource < 4
                and all(c == 2016 + resource for c in columns)
            )
            assert charge == (8 if resource < 2 else -2)
            stats["resource"] += 1
        else:
            assert record[6] == "W"
            recipes.add(literal(shape, [charge, *columns, *map(int, record[7:])], dom))
        parts = [split(g, c) for g, c in zip(q, columns)]
        if k == "L":
            assert charge + sum(max(v) for v in parts) <= 0
            return
        for v in product(*parts):
            if charge + sum(v) <= 0:
                stats["budget boxes"] += 1
                continue
            nxt = [reverse[s, p[z]] for p, z, s in zip(parts, v, deg)]
            stats["child boxes"] += 1
            visit(canon(nxt), vol)

    visit(canon([start[s] for s in deg]))
    assert seen == set(nodes)
    assert not stats["G"] and not stats["resource"]
    print(
        shape,
        "automorphisms",
        len(autos),
        "nodes",
        len(nodes),
        "raw literal choices",
        len(recipes),
        "counts",
        dict(stats),
        flush=True,
    )
    return stats
