#include "price.hpp"
#include <fstream>
#include <iostream>
#include <set>
using Profile = std::array<std::int8_t, 261>;
using Link = std::array<U, 11>;
struct Cone {
    const Link &g;
    std::array<std::int8_t, 2048> memo{};
    std::array<bool, 2048> seen{};
    U live = 0;
    Cone(const Link &graph) : g(graph) {
        memo.fill(-1);
        for (U i = 0; i < 11; i++)
            if (g[i])
                live |= 1u << i;
    }
    int maximum(U free) {
        if (!free)
            return 0;
        auto &val = memo[free];
        if (val != -1)
            return val;
        U v = std::countr_zero(free), rest = free ^ (1u << v);
        int best = maximum(rest);
        for (U o = rest & g[v]; o; o &= o - 1)
            best = std::max(best, 1 + maximum(rest ^ (o & -o)));
        return val = best;
    }
    bool test(U bought) {
        if (seen[bought])
            return false;
        seen[bought] = true;
        int cost = std::popcount(bought);
        if (2 * cost > std::popcount(live))
            return false;
        U remain = live ^ bought, forced = 0, branch = 0;
        for (U s = remain; s; s &= s - 1) {
            U v = std::countr_zero(s), n = g[v] & remain;
            if (!n)
                continue;
            if (std::has_single_bit(n)) {
                forced |= 1u << v;
                continue;
            }
            U a = n & -n, b = n ^ a;
            branch = (1u << v) | a | (b & -b);
            break;
        }
        if (!branch)
            return std::popcount(forced) / 2 + maximum(live ^ forced) >= cost;
        for (U o = branch; o; o &= o - 1)
            if (test(bought | (o & -o)))
                return true;
        return false;
    }
};
int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    std::ofstream out(argv[1], std::ios::binary);
    if (!out)
        return 2;
    Atlas atlas;
    std::map<std::pair<U, U>, bool> cone_cache;
    std::set<Profile> profiles;
    std::array<U, 5> w{};
    int total = 0, illegal = 0, single = 0, stable = 0;
    for (w[0] = 0; w[0] < 16; ++w[0])
        for (w[1] = w[0]; w[1] < 16; ++w[1])
            for (w[2] = w[1]; w[2] < 16; ++w[2])
                for (w[3] = w[2]; w[3] < 16; ++w[3])
                    for (w[4] = w[3]; w[4] < 16; ++w[4]) {
                        U rows = 0;
                        std::array<U, 4> contacts{};
                        for (U i = 0; i < 5; i++) {
                            rows |= w[i] << (4 * i);
                            for (U j = 0; j < 4; j++)
                                contacts[j] += (w[i] >> j) & 1;
                        }
                        if (contacts[0] > 2 || contacts[1] > 2 || contacts[2] > 3 ||
                            contacts[3] > 3)
                            continue;
                        for (U m = 0; m < 1024; m++) {
                            U code = rows | (m << 20);
                            Link g{};
                            auto add = [&](U a, U b) {
                                g[a] |= 1u << b;
                                g[b] |= 1u << a;
                            };
                            for (U i = 0; i < 5; i++)
                                for (U j = i + 1; j < 9; j++)
                                    if (geom.edge[i][j] & code)
                                        add(i, j);
                            bool ok = true;
                            for (U i = 0; i < 5; i++) {
                                int deg = std::popcount(g[i]);
                                if (deg == 1 || deg > 5)
                                    ok = false;
                            }
                            if (!ok)
                                continue;
                            ++total;
                            for (U i = 5; i < 9; i++) {
                                add(9, i);
                                add(10, i);
                            }
                            add(9, 10);
                            add(5, 6);
                            U both = g[5] & g[6] & 31;
                            int charge = std::popcount(both);
                            for (U i = 0; i < 5; i++)
                                for (U j = i + 1; j < 5; j++)
                                    if ((both & (1u << i)) && (both & (1u << j)) &&
                                        (g[i] & (1u << j)))
                                        ++charge;
                            for (U v = 0; v < 11; v++) {
                                int faces = 0;
                                for (U s = g[v]; s; s &= s - 1) {
                                    U i = std::countr_zero(s);
                                    faces += std::popcount((s & (s - 1)) & g[i]);
                                }
                                if (faces > 5) {
                                    ok = false;
                                    break;
                                }
                            }
                            if (!ok || charge > 2) {
                                ++illegal;
                                continue;
                            }
                            Canon canon(code);
                            auto [it, isnew] = cone_cache.try_emplace({canon.code, canon.masks[3]});
                            if (isnew)
                                it->second = Cone(g).test(0);
                            if (it->second) {
                                ++single;
                                continue;
                            }
                            ++stable;
                            auto &t = atlas.table(canon.code);
                            Profile r;
                            for (U b = 0; b < 16; b++)
                                for (U f = 0; f < 16; f++)
                                    r[16 * b + f] = t[16 * canon.masks[b] + canon.masks[f]];
                            for (U j = 0; j < 4; j++)
                                r[256 + j] = -int(contacts[j]);
                            r[260] = -charge;
                            profiles.insert(r);
                        }
                    }
    for (auto &q : profiles)
        out.write(reinterpret_cast<const char *>(q.data()), q.size());
    std::cout << "encodings " << total << " local exclusions " << illegal
              << " single-center reductions " << single << " retained " << stable
              << " full profiles " << profiles.size() << " price orbits " << atlas.combined.size()
              << std::endl;
    if (!out || total != 1156247 || illegal != 23764 || single != 776287 || stable != 356196 ||
        profiles.size() != 227638)
        return 3;
}
