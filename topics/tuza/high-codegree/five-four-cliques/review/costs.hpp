#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <map>
#include <stdexcept>
#include <tuple>
using U = unsigned;
using Table = std::array<std::int8_t, 4096>;
struct Prices {
    // Exact marking: initially the table key is the set of anchor ends used
    // by M and the anchor spokes forced by the chosen fresh vertices.
    std::array<U, 3> anchors{}, inside{}, paired{};
    Table values;
    U active = 0;
    explicit Prices(U encoded) {
        values.fill(20);
        for (U v = 0; v < 3; v++)
            anchors[v] = (encoded >> (6 * v)) & 63;
        for (U i = 0, k = 18; i < 3; i++)
            for (U j = i + 1; j < 3; j++, k++)
                if (encoded & (1u << k)) {
                    inside[i] |= 1u << j;
                    inside[j] |= 1u << i;
                }
        for (U v = 0; v < 3; v++)
            if (anchors[v] || inside[v])
                active |= 1u << v;
        enumerate(active, 0, 0, 0);
        for (U u = 0; u < 64; u++)
            for (U bit = 1; bit < 64; bit *= 2)
                for (U f = 0; f < 64; f++)
                    if (!(f & bit)) {
                        auto &ia = values[64 * u + f], &ib = values[64 * u + (f | bit)];
                        int lo = ia, hi = ib;
                        ia = std::min(lo, 1 + hi);
                        ib = std::min(lo, hi);
                    }
        for (U bit = 1; bit < 64; bit *= 2)
            for (U u = 0; u < 64; u++)
                if (u & bit)
                    for (U f = 0; f < 64; f++)
                        values[64 * u + f] =
                            std::min(values[64 * u + f], values[64 * (u ^ bit) + f]);
        for (U u = 0; u < 32; u++)
            for (U f = 0; f < 64; f++)
                std::swap(values[64 * u + f], values[64 * (63 ^ u) + f]);
    }
    void enumerate(U available, U used, U internal_m, int n) {
        if (!available) {
            for (U q = 0; q < 8; q++) {
                if (q & ~active)
                    continue;
                bool feasible = true;
                U forced = 0;
                for (U v = 0; v < 3; v++)
                    if (!(q & (1u << v))) {
                        forced |= anchors[v] & ~paired[v];
                        if (inside[v] & ~q & ~((internal_m >> (3 * v)) & 7))
                            feasible = false;
                    }
                if (feasible) {
                    auto &value = values[64 * used + forced];
                    value = std::min<int>(value, std::popcount(q) - n);
                }
            }
            return;
        }
        U i = std::countr_zero(available), rest = available ^ (1u << i);
        enumerate(rest, used, internal_m, n);
        for (U options = anchors[i] & ~used; options; options &= options - 1) {
            U take = options & -options;
            paired[i] = take;
            enumerate(rest, used | take, internal_m, n + 1);
            paired[i] = 0;
        }
        for (U options = inside[i] & rest; options; options &= options - 1) {
            U j = std::countr_zero(options);
            enumerate(rest ^ (1u << j), used,
                      internal_m | (1u << (3 * i + j)) | (1u << (3 * j + i)), n + 1);
        }
    }
};
struct Canonical {
    U code;
    std::array<U, 64> masks{};
    explicit Canonical(U raw) {
        std::array<U, 3> p = {0, 1, 2};
        code = ~0u;
        do {
            std::array<std::pair<U, U>, 6> columns{};
            for (U a = 0; a < 6; a++) {
                U col = 0;
                for (U i = 0; i < 3; i++)
                    col |= ((raw >> (6 * p[i] + a)) & 1u) << i;
                columns[a] = {col, a};
            }
            std::sort(columns.begin(), columns.end());
            U canonical = 0;
            for (U a = 0; a < 6; a++)
                for (U i = 0; i < 3; i++)
                    canonical |= ((columns[a].first >> i) & 1u) << (6 * i + a);
            for (U i = 0, k = 0; i < 3; i++)
                for (U j = i + 1; j < 3; j++, k++) {
                    U a = std::min(p[i], p[j]), b = std::max(p[i], p[j]);
                    U orig = a == 0 ? b - 1 : 2;
                    canonical |= ((raw >> (18 + orig)) & 1u) << (18 + k);
                }
            if (canonical >= code)
                continue;
            code = canonical;
            for (U s = 0; s < 64; s++) {
                U out = 0;
                for (U a = 0; a < 6; a++)
                    out |= ((s >> columns[a].second) & 1u) << a;
                masks[s] = out;
            }
        } while (std::next_permutation(p.begin(), p.end()));
    }
};
