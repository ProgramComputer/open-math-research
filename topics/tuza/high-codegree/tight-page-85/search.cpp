// The nine-vertex core has three centers and five boundary spokes per center.
// Enumerate every core packing and every inclusion-minimal triangle cover.
#include "wing.hpp"
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <tuple>
#include <vector>
using U = unsigned;
const std::array<std::array<U, 5>, 3> arm = {{{3, 4, 5, 6, 7}, {3, 4, 5, 6, 8}, {3, 4, 5, 7, 8}}};
struct Pattern {
    U edges;
    unsigned long long which;
    U b[3];
    int count;
};
struct Cover {
    U edges, f[3];
};
struct Core {
    std::array<U, 9> graph{};
    U edge_id[9][9]{}, rim_mask = 0;
    std::vector<U> tri;
    std::vector<Pattern> packs;
    std::vector<Cover> covers;
    std::set<U> visited;
    void visit_cover(U selected) {
        if (!visited.insert(selected).second)
            return;
        for (U m : tri)
            if (!(m & selected)) {
                for (U opts = m; opts; opts &= opts - 1)
                    visit_cover(selected | (opts & -opts));
                return;
            }
        U necessary = 0;
        for (U m : tri)
            if (std::has_single_bit(m & selected))
                necessary |= (m & selected);
        if (necessary != selected)
            return;
        Cover h{};
        h.edges = selected;
        for (U c = 0; c < 3; c++)
            for (U a = 0; a < 5; a++)
                if (edge_id[c][arm[c][a]] & selected)
                    h.f[c] |= 1u << a;
        covers.push_back(h);
    }
    Core(U left, U right, U cross, U other) {
        auto join = [&](U a, U b) {
            graph[a] |= 1u << b;
            graph[b] |= 1u << a;
        };
        join(0, 1);
        for (U c : {0u, 1u})
            for (U a = 2; a <= 6; a++)
                join(c, a);
        for (U c : {2u, 6u})
            for (U a = 3; a < 6; a++)
                join(c, a);
        join(0, 7);
        join(1, 8);
        join(2, 7);
        join(2, 8);
        for (U a = 0; a < 3; a++) {
            if (left & (1u << a))
                join(3 + a, 7);
            if (right & (1u << a))
                join(3 + a, 8);
        }
        if (cross)
            join(7, 8);
        if (other & 1)
            join(6, 7);
        if (other & 2)
            join(6, 8);
        U idx = 0;
        for (U u = 0; u < 9; u++)
            for (U v = u + 1; v < 9; v++)
                if (graph[u] & (1u << v)) {
                    edge_id[u][v] = edge_id[v][u] = 1u << idx++;
                    if (u >= 3)
                        rim_mask |= edge_id[u][v];
                }
        for (U u = 0; u < 3; u++)
            for (U v = u + 1; v < 9; v++)
                for (U t = v + 1; t < 9; t++) {
                    if (edge_id[u][v] && edge_id[u][t] && edge_id[v][t])
                        tri.push_back(edge_id[u][v] | edge_id[u][t] | edge_id[v][t]);
                }
        packs.push_back({});
        for (U t = 0; t < tri.size(); ++t) {
            unsigned n = packs.size();
            for (U i = 0; i < n; i++)
                if (!(packs[i].edges & tri[t])) {
                    Pattern p = packs[i];
                    p.edges |= tri[t];
                    p.which |= 1ull << t;
                    p.count++;
                    packs.push_back(p);
                }
        }
        for (auto &p : packs)
            for (U c = 0; c < 3; c++)
                for (U a = 0; a < 5; a++)
                    if (edge_id[c][arm[c][a]] & p.edges)
                        p.b[c] |= 1u << a;
        visit_cover(0);
        visited.clear();
    }
    void solve(U a, U b, U z) {
        std::array<Wing, 3> ws = {Wing(a), Wing(b), Wing(z)};
        std::array<std::array<signed char, 1024>, 3> prices;
        for (U c = 0; c < 3; ++c)
            for (U k = 0; k < 1024; k++)
                prices[c][k] = ws[c].price(k / 32, k % 32);
        int optimum = 100;
        unsigned long long bestp = 0;
        U bestx = 0;
        for (const auto &p : packs) {
            U rims = p.edges & rim_mask;
            const auto *A = prices[0].data() + 32 * p.b[0];
            const auto *B = prices[1].data() + 32 * p.b[1];
            const auto *C = prices[2].data() + 32 * p.b[2];
            for (const auto &h : covers) {
                U x = h.edges | rims;
                int score = std::popcount(x) - 2 * p.count + A[h.f[0]] + B[h.f[1]] + C[h.f[2]];
                if (score < optimum) {
                    optimum = score;
                    bestp = p.which;
                    bestx = x;
                }
            }
        }
        std::cout << optimum << ' ' << bestp << ' ' << bestx << ' ' << packs.size() << ' '
                  << covers.size() << std::endl;
    }
};
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    U l = std::stoul(argv[1]), r = std::stoul(argv[2]);
    if (l >= 8 || r >= 8)
        return 2;
    std::map<std::pair<U, U>, Core> cores;
    U cross, o, a, b, z;
    while (std::cin >> cross >> o >> a >> b >> z) {
        if (cross > 1 || o >= 4 || a >= (1u << 26) || b >= (1u << 26) || z >= (1u << 26))
            return 2;
        auto [place, fresh] = cores.try_emplace({cross, o}, l, r, cross, o);
        place->second.solve(a, b, z);
    }
}
