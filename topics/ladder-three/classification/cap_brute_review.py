from components import rows, laguerre_numerator


def ladder(n):
    return [(k, k + n) for k in range(n)] + [
        (r * n + k, r * n + k + 1) for r in range(2) for k in range(n - 1)
    ]


def counts(n):
    edges = ladder(n)
    by_cap = [[0] * (n + 1) for _ in range(len(edges) + 1)]
    for mask in range(1 << len(edges)):
        neighbors = [[] for _ in range(2 * n)]
        for k, (u, v) in enumerate(edges):
            if mask & (1 << k):
                neighbors[u].append(v)
                neighbors[v].append(u)
        used = set()
        sizes = []
        for u, adj in enumerate(neighbors):
            if not adj or u in used:
                continue
            todo = [u]
            used.add(u)
            degree_sum = 0
            while todo:
                cur = todo.pop()
                degree_sum += len(neighbors[cur])
                for v in neighbors[cur]:
                    if v not in used:
                        todo.append(v)
                        used.add(v)
            sizes.append(degree_sum // 2)
        for cap in range(max(sizes, default=0), len(edges) + 1):
            by_cap[cap][len(sizes)] += 1
    return by_cap


if __name__ == '__main__':
    for n in range(1, 6):
        for cap, brute in enumerate(counts(n)):
            if cap:
                assert dict(rows(cap, n))[n] == brute, (cap, n, brute)
    print('All 35 positive caps through five columns match direct enumeration')
    for cap in [7, 8]:
        p = dict(rows(cap, 8))[8]
        print(cap, p, laguerre_numerator(p, -4, 1))
