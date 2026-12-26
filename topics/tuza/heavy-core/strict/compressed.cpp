// Enumerate triangle-free direct links and forests of thin paths.
// C++17, h <= 8. No input or external graph generator is needed.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <utility>
#include <vector>

using namespace std;
constexpr int limit = 8;
using Graph = array<int, limit>;
using Pair = pair<int, int>;

int bit(int v) { return 1 << v; }
int size_of(int mask) { return __builtin_popcount(unsigned(mask)); }
int first(int mask) { return __builtin_ctz(unsigned(mask)); }

void connect(Graph &g, int x, int y) {
    g[x] |= bit(y);
    g[y] |= bit(x);
}

// Use a canonical adjacency matrix to keep one copy of each graph.
Graph canonical(const Graph &g, int n) {
    array<int, limit> p{};
    iota(p.begin(), p.end(), 0);
    Graph result = g;
    do {
        Graph h{};
        for (int x = 0; x < n; ++x)
            for (int y = 0; y < x; ++y)
                if (g[p[x]] & bit(p[y])) connect(h, x, y);
        result = min(result, h);
    } while (next_permutation(p.begin(), p.begin() + n));
    return result;
}

set<Graph> grow(const set<Graph> &previous, int n) {
    set<Graph> result;
    for (const auto &old : previous) {
        for (int neighbors = 0; neighbors < bit(n - 1); ++neighbors) {
            Graph g = old;
            bool ok = true;
            for (int j = 0; j < n - 1; ++j) {
                if (!(neighbors & bit(j))) continue;
                if (old[j] & neighbors) { ok = false; break; }
                connect(g, n - 1, j);
            }
            if (ok) result.insert(canonical(g, n));
        }
    }
    return result;
}

struct Audit {
    int n, all, paths;
    Graph g, deficit, component;
    array<Pair, limit> ends;
    uint64_t count = 0;
    int exceptional = 0;

    bool matching(int free, int need) const {
        if (need <= 0) return true;
        if (size_of(free) < 2 * need) return false;
        int x = first(free);
        int rest = free ^ bit(x);
        if (matching(rest, need)) return true;
        for (int z = rest & g[x]; z; z &= z - 1)
            if (matching(rest ^ bit(first(z)), need - 1)) return true;
        return false;
    }

    // Select omitted terminal spokes in decreasing order. Any direct
    // edge between omissions must be added to the direct matching.
    bool omit(int free, int chosen, int need, int options) const {
        if (matching(free, need)) return true;
        for (int z = options; z; z &= z - 1) {
            int v = first(z);
            int previous = chosen & g[v];
            if (size_of(previous) > 1) continue;
            int required = previous ? previous | bit(v) : 0;
            if (required & ~free) continue;
            if (omit(free ^ required, chosen | bit(v),
                     need - 1 - int(previous != 0), options & (bit(v) - 1)))
                return true;
        }
        return false;
    }

    bool orient(int index, int used, int required, int odd) const {
        if (index == paths)
            return omit(all ^ used, 0, n - paths, all ^ required);
        auto [x, y] = ends[index];
        int a = bit(x), b = bit(y);
        if (odd & bit(index))
            return orient(index + 1, used, required | a | b, odd) ||
                (!(used & (a | b)) &&
                 orient(index + 1, used | a | b, required, odd));
        return (!(used & a) && orient(index + 1, used | a, required | b, odd)) ||
               (!(used & b) && orient(index + 1, used | b, required | a, odd));
    }

    bool expected(int odd) const {
        if (n != 8 || odd || (paths != 1 && paths != 3)) return false;
        Graph model{};
        for (auto [a,b] : vector<Pair>{{0,4},{0,5},{0,6},{1,4},{1,5},{1,6},
                                       {2,6},{2,7},{3,6},{3,7},{4,7},{5,7}})
            connect(model, a, b);
        Graph target{};
        connect(target, 2, 3);
        if (paths == 3) {
            connect(target, 0, 1);
            connect(target, 4, 5);
        }
        Graph p{}, f{};
        iota(p.begin(), p.end(), 0);
        do {
            f.fill(0);
            for (int i = 0; i < paths; ++i)
                connect(f, p[ends[i].first], p[ends[i].second]);
            if (f != target) continue;
            Graph h{};
            for (int x = 0; x < n; ++x)
                for (int y = 0; y < x; ++y)
                    if (g[x] & bit(y)) connect(h, p[x], p[y]);
            if (h == model) return true;
        } while (next_permutation(p.begin(), p.end()));
        return false;
    }

    void forests(int index, int last, int needed) {
        if (needed > 2 * (paths - index)) return;
        if (index == paths) {
            for (int odd = 0; odd < bit(paths); ++odd) {
                ++count;
                if (orient(0, 0, 0, odd)) continue;
                if (!expected(odd)) {
                    cerr << "Uncovered pattern" << endl;
                    exit(1);
                }
                ++exceptional;
            }
            return;
        }
        for (int x = 0; x < n; ++x) for (int y = 0; y < x; ++y) {
            int code = bit(x) | bit(y);
            if (code <= last || component[x] == component[y]) continue;
            auto saved = component;
            for (int i = 0; i < n; ++i)
                if (saved[i] == saved[y]) component[i] = saved[x];
            ends[index] = {x, y};
            int remaining = needed - (deficit[x] > 0) - (deficit[y] > 0);
            --deficit[x]; --deficit[y];
            forests(index + 1, code, remaining);
            ++deficit[x]; ++deficit[y];
            component = saved;
        }
    }

    void test(Graph direct) {
        g = direct;
        all = bit(n) - 1;
        int needed = 0;
        for (int i = 0; i < n; ++i) {
            component[i] = i;
            deficit[i] = 3 - size_of(g[i]);
            needed += max(0, deficit[i]);
        }
        // One and two forest components are treated in the proof.
        for (paths = (needed + 1) / 2; paths <= n - 3; ++paths)
            forests(0, 0, needed);
    }
};

int main() {
    set<Graph> graphs{Graph{}};
    for (int n = 1; n <= limit; ++n) {
        graphs = grow(graphs, n);
        Audit a{};
        a.n = n;
        for (const auto &g : graphs) a.test(g);
        cout << n << " terminals, " << graphs.size() << " direct graphs, "
             << a.count << " patterns, " << a.exceptional << " exceptions" << endl;
    }
}
