"""Independent component enumeration for the small ladder rows."""
import four_intervals


def enumerate_row(n):
    if n == 0:
        return [1]
    edges = [(2 * col, 2 * col + 1) for col in range(n)]
    edges.extend((2 * col + rail, 2 * (col + 1) + rail)
                 for col in range(n - 1) for rail in range(2))
    counts = [0] * (n + 1)
    for mask in range(1 << len(edges)):
        parent = list(range(2 * n))
        component_edges = [0] * (2 * n)

        def root(vertex):
            while parent[vertex] != vertex:
                vertex = parent[vertex]
            return vertex

        while mask:
            bit = mask & -mask
            mask ^= bit
            left, right = edges[bit.bit_length() - 1]
            left, right = root(left), root(right)
            if left == right:
                component_edges[left] += 1
            else:
                parent[right] = left
                component_edges[left] += component_edges[right] + 1
                component_edges[right] = 0
            if component_edges[left] > 4:
                break
        else:
            counts[sum(size > 0 for size in component_edges)] += 1
    return counts


if __name__ == "__main__":
    _, rows = four_intervals.construct_recurrence()
    for n in range(8):
        direct = enumerate_row(n)
        assert direct == [(-1)**j * rows[n][j] for j in range(n + 1)]
        print(n, direct, flush=True)
