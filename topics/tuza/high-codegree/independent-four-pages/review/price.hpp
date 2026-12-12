// Prices from explicit rim matchings and proposed sets of purchased spokes.
// The unpaid rims are tracked as a labelled edge mask.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <map>
#include <stdexcept>
#include <vector>
using U = unsigned;
using Cost = std::array<std::int8_t, 256>;
struct Data {
    Cost selective, full;
};

struct Geometry {
    std::array<std::array<U, 9>, 9> edge{};
    std::array<U, 9> incident{};
    Geometry() {
        for (U i = 0; i < 5; i++)
            for (U a = 0; a < 4; a++)
                join(i, 5 + a, 4 * i + a);
        for (U i = 0, j = 20; i < 5; i++)
            for (U k = i + 1; k < 5; k++)
                join(i, k, j++);
    }
    void join(U i, U j, U k) {
        U bit = 1u << k;
        edge[i][j] = edge[j][i] = bit;
        incident[i] |= bit;
        incident[j] |= bit;
    }
};
inline const Geometry geom;

struct Reorder {
    std::array<std::array<U, 32>, 120> moved{};
    std::array<std::vector<U>, 1024> optimal;
    std::array<U, 1024> internal{};
    Reorder() {
        std::array<U, 5> p = {0, 1, 2, 3, 4};
        U pi = 0;
        internal.fill(1024);
        do {
            for (U s = 0; s < 32; s++)
                for (U j = 0; j < 5; j++)
                    moved[pi][s] |= ((s >> p[j]) & 1u) << j;
            for (U m = 0; m < 1024; m++) {
                U val = 0;
                for (U i = 0, k = 0; i < 5; i++)
                    for (U j = i + 1; j < 5; j++, k++)
                        if ((geom.edge[p[i]][p[j]] >> 20) & m)
                            val |= 1u << k;
                if (val < internal[m]) {
                    optimal[m].clear();
                    internal[m] = val;
                }
                if (val == internal[m])
                    optimal[m].push_back(pi);
            }
            ++pi;
        } while (std::next_permutation(p.begin(), p.end()));
    }
};
inline const Reorder reorder;

struct Canon {
    U code;
    std::array<U, 16> masks{};
    Canon(U input) {
        U graph = input >> 20;
        std::array<U, 4> columns{}, order{};
        for (U a = 0; a < 4; a++)
            for (U i = 0; i < 5; i++)
                columns[a] |= ((input >> (4 * i + a)) & 1u) << i;
        U best = 1u << 20;
        for (U p : reorder.optimal[graph]) {
            std::array<std::pair<U, U>, 4> tmp;
            for (U a = 0; a < 4; a++)
                tmp[a] = {reorder.moved[p][columns[a]], a};
            std::sort(tmp.begin(), tmp.end());
            U word = 0;
            for (U j = 0; j < 4; j++)
                word |= tmp[j].first << (5 * j);
            if (word < best) {
                best = word;
                for (U j = 0; j < 4; j++)
                    order[j] = tmp[j].second;
            }
        }
        code = reorder.internal[graph] << 20;
        for (U j = 0; j < 4; j++)
            for (U i = 0; i < 5; i++)
                code |= ((best >> (5 * j + i)) & 1u) << (4 * i + j);
        for (U s = 0; s < 16; s++)
            for (U j = 0; j < 4; j++)
                masks[s] |= ((s >> order[j]) & 1u) << j;
    }
};

struct PriceBuilder {
    U edges;
    Data d;
    std::array<U, 512> unpurchased{};
    PriceBuilder(U input) : edges(input) {
        d.selective.fill(12);
        d.full.fill(12);
        for (U s = 0; s < 512; s++) {
            U residual = edges;
            for (U v = 0; v < 9; v++)
                if (s & (1u << v))
                    residual &= ~geom.incident[v];
            unpurchased[s] = residual;
        }
        visit(0, 0, 0, 0);
        for (Cost *t : {&d.selective, &d.full}) {
            // The first index initially specifies all permissible old
            // occupied spokes. Take minima over every superset of B.
            for (U b = 1; b < 16; b *= 2)
                for (U i = 0; i < 16; i++)
                    if (!(i & b))
                        for (U f = 0; f < 16; f++)
                            (*t)[16 * i + f] = std::min((*t)[16 * i + f], (*t)[16 * (i | b) + f]);
            // A spoke in F is free; any extra selected anchor costs one.
            for (U f = 1; f < 16; f *= 2)
                for (U s = 0; s < 16; s++)
                    if (!(s & f))
                        for (U b = 0; b < 16; b++) {
                            auto &lo = (*t)[16 * b + s], &hi = (*t)[16 * b + (s | f)];
                            int x = lo, y = hi;
                            lo = std::min(x, 1 + y);
                            hi = std::min(x, y);
                        }
        }
    }
    void visit(U pos, U endpoints, U paid, U used_incident) {
        if (pos < 5) {
            visit(pos + 1, endpoints, paid, used_incident);
            if (endpoints & (1u << pos))
                return;
            for (U j = pos + 1; j < 9; j++)
                if ((edges & geom.edge[pos][j]) && !(endpoints & (1u << j)))
                    visit(pos + 1, endpoints | (1u << pos) | (1u << j), paid | geom.edge[pos][j],
                          used_incident | geom.incident[pos] | geom.incident[j]);
            return;
        }
        int nmatch = std::popcount(paid);
        for (U purchased = 0; purchased < 512; purchased++) {
            U f = purchased >> 5;
            U remaining = unpurchased[purchased] & ~paid;
            if (remaining & used_incident)
                continue;
            U allowed = 15 ^ (endpoints >> 5);
            int val = std::popcount(purchased & 31u) - nmatch;
            if (!remaining) {
                auto &full = d.full[16 * allowed + f];
                full = std::min<int>(full, val);
            } else {
                for (U a = 0; a < 4; a++)
                    if (remaining & geom.incident[5 + a])
                        allowed &= ~(1u << a);
            }
            auto &selective = d.selective[16 * allowed + f];
            selective = std::min<int>(selective, val);
        }
    }
};

struct Atlas {
    std::map<U, Data> base;
    std::map<U, Cost> combined;
    const Data &raw(U code) {
        auto it = base.find(code);
        if (it == base.end())
            it = base.emplace(code, PriceBuilder(code).d).first;
        return it->second;
    }
    const Cost &table(U shape) {
        auto [where, fresh] = combined.try_emplace(shape);
        if (!fresh)
            return where->second;
        Cost &result = where->second;
        result = raw(shape).selective;
        for (U i = 0; i < 5; i++)
            for (U j = i + 1; j < 5; j++)
                for (U k = j + 1; k < 9; k++) {
                    U tri = geom.edge[i][j] | geom.edge[i][k] | geom.edge[j][k];
                    if ((shape & tri) != tri)
                        continue;
                    Canon left(shape ^ tri);
                    auto &full = raw(left.code).full;
                    for (U b = 0; b < 16; b++)
                        for (U f = 0; f < 16; f++)
                            result[16 * b + f] = std::min<int>(
                                result[16 * b + f], 1 + full[16 * left.masks[b] + left.masks[f]]);
                }
        return result;
    }
};
