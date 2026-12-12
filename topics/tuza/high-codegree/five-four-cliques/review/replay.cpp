// Replay all private-neighbor configurations, simultaneously across rooted cases.
#include "costs.hpp"
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using M = std::uint64_t;
constexpr U width = 2948, chunks = (width + 63) / 64;
using Bits = std::array<M, chunks>;
struct Case {
    std::array<int, 6> old_degree{};
    std::map<U, int> offers;
};

int main() {
    const std::array<U, 6> anchors = {3, 4, 7, 8, 9, 10};
    std::map<U, Table> endpoint;
    auto table = [&](U code) -> const Table & {
        auto it = endpoint.find(code);
        if (it == endpoint.end())
            it = endpoint.emplace(code, Prices(code).values).first;
        return it->second;
    };
    std::vector<Case> cases;
    U id, z, cross, a, b, n;
    M graph;
    while (std::cin >> id >> z >> cross >> graph >> a >> b >> n) {
        if (!n)
            throw std::runtime_error("empty family");
        U adj[11]{};
        for (U i = 0, j = 0; i < 11; i++)
            for (U k = i + 1; k < 11; k++, j++)
                if (graph & (M(1) << j)) {
                    adj[i] |= 1u << k;
                    adj[k] |= 1u << i;
                }
        Case row;
        for (U j = 0; j < 6; j++)
            row.old_degree[j] = std::popcount(adj[2] & adj[anchors[j]]);
        const Table &left = table(a), &right = table(b);
        for (U k = 0; k < n; k++) {
            U bx, fx, by, fy, bz, fz;
            int d;
            std::cin >> bx >> fx >> by >> fy >> bz >> fz >> d;
            if (!std::cin || std::max({bx, fx, by, fy, bz, fz}) >= 64)
                throw std::runtime_error("bad core profile");
            int cost = d + left[64 * bx + fx] + right[64 * by + fy];
            U key = 64 * bz + fz;
            auto [it, fresh] = row.offers.emplace(key, cost);
            if (!fresh)
                it->second = std::min(it->second, cost);
        }
        cases.push_back(std::move(row));
    }
    if (cases.size() != width)
        throw std::runtime_error("wrong number of rooted cases");
    std::vector<Bits> accepted(7 * 4096), legal(4096);
    std::array<int, 4096> priority{};
    for (U i = 0; i < cases.size(); ++i) {
        U j = i / 64;
        M bit = M(1) << (i % 64);
        for (auto [key, d] : cases[i].offers) {
            for (int p = -3; p <= 3; p++)
                if (p + d <= 0)
                    accepted[7 * key + 3 + p][j] |= bit;
            priority[key] += std::clamp(4 - d, 0, 7);
        }
        for (U degree = 0; degree < 4096; degree++) {
            bool ok = true;
            for (U h = 0; h < 6; h++) {
                int d = cases[i].old_degree[h] + ((degree >> (2 * h)) & 3);
                if (d < 2 || d > 5) {
                    ok = false;
                    break;
                }
            }
            if (ok)
                legal[degree][j] |= bit;
        }
    }
    std::array<U, 4096> order{};
    std::iota(order.begin(), order.end(), 0);
    std::sort(order.begin(), order.end(), [&](U x, U y) { return priority[x] > priority[y]; });
    std::map<U, Table> orbit;
    std::array<unsigned, 4> compact{};
    std::uint64_t padded = 0, comparisons = 0;
    for (U size = 0; size <= 3; size++) {
        std::array<U, 3> rows{};
        std::vector<std::pair<U, U>> pairs;
        for (U i = 0; i < size; i++)
            for (U j = i + 1; j < size; j++)
                pairs.emplace_back(i, j);
        auto generate = [&](auto &&next, U pos) -> void {
            if (pos < size) {
                for (rows[pos] = pos ? rows[pos - 1] : 0; rows[pos] < 64; rows[pos]++)
                    next(next, pos + 1);
                return;
            }
            U base = 0, contact = 0, zero = 0;
            for (U i = 0; i < size; i++) {
                base |= rows[i] << (6 * i);
                if (!rows[i])
                    ++zero;
                for (U j = 0; j < 6; j++)
                    contact += ((rows[i] >> j) & 1u) << (2 * j);
            }
            for (U inside = 0; inside < (1u << pairs.size()); ++inside) {
                U code = base;
                std::array<U, 3> d{};
                for (U i = 0; i < size; i++)
                    d[i] = std::popcount(rows[i]);
                for (U j = 0; j < pairs.size(); j++)
                    if (inside & (1u << j)) {
                        auto [a, b] = pairs[j];
                        ++d[a];
                        ++d[b];
                        unsigned position = a == 0 ? b - 1 : 2;
                        code |= 1u << (18 + position);
                    }
                bool ok = true;
                for (U i = 0; i < size; i++)
                    if (d[i] < 2 || d[i] > 5)
                        ok = false;
                if (!ok)
                    continue;
                ++compact[size];
                U padding = 3 - size, ways = 1;
                for (U i = 1; i <= padding; i++)
                    ways = ways * (zero + i) / i;
                padded += ways;
                Bits todo = legal[contact];
                bool covered = false;
                Canonical canon(code);
                auto it = orbit.find(canon.code);
                if (it == orbit.end())
                    it = orbit.emplace(canon.code, Prices(canon.code).values).first;
                const Table &price = it->second;
                for (U key : order) {
                    if (!priority[key])
                        break;
                    int marginal = price[64 * canon.masks[key / 64] + canon.masks[key % 64]];
                    if (marginal < -3 || marginal > 3)
                        throw std::runtime_error("price out of range");
                    const Bits &hits = accepted[7 * key + 3 + marginal];
                    M remaining = 0;
                    for (U w = 0; w < chunks; w++) {
                        todo[w] &= ~hits[w];
                        remaining |= todo[w];
                    }
                    ++comparisons;
                    if (!remaining) {
                        covered = true;
                        break;
                    }
                }
                if (!covered)
                    throw std::runtime_error("uncovered pivot graph " + std::to_string(code));
            }
        };
        generate(generate, 0);
    }
    std::cout << "Compact pivot graphs by outside order:";
    for (auto c : compact)
        std::cout << ' ' << c;
    std::cout << "; " << padded << " padded; " << orbit.size() << " wing orbits; zero gaps on all "
              << width << " crosses\n";
    if (padded != 208944)
        throw std::runtime_error("wrong domain multiplicity");
}
