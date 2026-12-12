// Stream ordinary link graphs from geng and test the two local Hall inequalities.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

namespace {
using Mask = unsigned;
constexpr unsigned max_order = 11;
using VertexSets = std::array<Mask, max_order>;

struct Graph {
    unsigned order;
    VertexSets neighbors{};
};

Graph graph6(const std::string& row, unsigned order) {
    unsigned pairs = order * (order - 1) / 2;
    if (row.size() != 1 + (pairs + 5) / 6 || row[0] != char(63 + order))
        throw std::runtime_error("unexpected graph6 order or length");
    Graph graph{order};
    unsigned bit = 0;
    for (unsigned v = 1; v < order; ++v) {
        for (unsigned u = 0; u < v; ++u, ++bit) {
            unsigned payload = unsigned(row[1 + bit / 6]) - 63;
            if (payload >= 64) throw std::runtime_error("invalid graph6 byte");
            if (payload & (32U >> (bit % 6))) {
                graph.neighbors[u] |= 1U << v;
                graph.neighbors[v] |= 1U << u;
            }
        }
    }
    for (unsigned u = 0; u < order; ++u) {
        int degree = std::popcount(graph.neighbors[u]);
        if (degree < 2 || degree > 5) throw std::runtime_error("unexpected vertex degree");
    }
    return graph;
}

bool ordinary_incidence(const Graph& graph, VertexSets& incident) {
    unsigned triangles = 0;
    for (unsigned u = 0; u < graph.order; ++u) {
        Mask later = graph.neighbors[u] & (~0U << (u + 1));
        for (Mask vs = later; vs; vs &= vs - 1) {
            unsigned v = std::countr_zero(vs);
            Mask common = later & graph.neighbors[v] & (~0U << (v + 1));
            for (Mask ws = common; ws; ws &= ws - 1) {
                unsigned w = std::countr_zero(ws);
                // Before the first offending triangle there are at most floor(11*5/3).
                Mask face = 1U << triangles++;
                for (unsigned x : {u, v, w}) {
                    incident[x] |= face;
                    if (std::popcount(incident[x]) > 5) return false;
                }
            }
        }
    }
    return true;
}

using Five = std::array<unsigned, 5>;

template<typename HasEdge>
unsigned rim_code(const Five& order, HasEdge has_edge) {
    unsigned code = 0, bit = 0;
    for (unsigned i = 0; i < order.size(); ++i)
        for (unsigned j = i + 1; j < order.size(); ++j, ++bit)
            if (has_edge(order[i], order[j])) code |= 1U << bit;
    return code;
}

// These are the four unlabeled rims of requesting spokes in the 54 unremoved
// baseline exceptions. census.py derives and checks these four representatives.
std::array<bool, 1024> compatible_rims() {
    std::array<bool, 1024> compatible{};
    for (unsigned representative : {59U, 62U, 185U, 220U}) {
        std::array<Mask, 5> rim{};
        unsigned edge = 0;
        for (unsigned i = 0; i < 5; ++i)
            for (unsigned j = i + 1; j < 5; ++j, ++edge)
                if (representative & (1U << edge)) {
                    rim[i] |= 1U << j;
                    rim[j] |= 1U << i;
                }
        Five order{0, 1, 2, 3, 4};
        do {
            compatible[rim_code(order, [&](unsigned a, unsigned b) { return rim[a] & (1U << b); })] = true;
        } while (std::next_permutation(order.begin(), order.end()));
    }
    return compatible;
}

struct Profile {
    bool baseline_failure = false;
    Mask vulnerable = 0;
};

Profile profile(const Graph& graph, const VertexSets& incident, const std::array<bool, 1024>& compatible) {
    Mask requests = 0;
    for (unsigned v = 0; v < graph.order; ++v)
        if (std::popcount(incident[v]) == 5) requests |= 1U << v;
    if (std::popcount(requests) < 3) return {};
    Mask candidates = 0;
    for (Mask vs = requests; vs; vs &= vs - 1) {
        unsigned v = std::countr_zero(vs);
        if (std::popcount(graph.neighbors[v]) != 5) continue;
        Five order{};
        unsigned i = 0;
        for (Mask nb = graph.neighbors[v]; nb; nb &= nb - 1)
            order[i++] = std::countr_zero(nb);
        if (compatible[rim_code(order, [&](unsigned a, unsigned b) { return graph.neighbors[a] & (1U << b); })])
            candidates |= 1U << v;
    }

    Profile result;
    for (Mask subset = requests; subset; subset = (subset - 1) & requests) {
        int count = std::popcount(subset);
        // Nonempty subsets of at most two requests hit at least five triangles,
        // already enough for their augmented demand (at most 9/2).
        if (count < 3) continue;
        Mask supply = 0;
        for (Mask vs = subset; vs; vs &= vs - 1) supply |= incident[std::countr_zero(vs)];
        int hits = std::popcount(supply);
        if (hits < 2 * count) return {true, 0};
        Mask in_debt = subset & candidates;
        if (4 * hits < 8 * count + std::popcount(in_debt)) result.vulnerable |= in_debt;
    }
    return result;
}
} // namespace

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    unsigned order = std::stoul(argv[1]);
    if (order < 3 || order > max_order) return 2;
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    const auto compatible = compatible_rims();
    std::uint64_t generated = 0, ordinary = 0, baseline = 0, vulnerable = 0;
    std::string row;
    while (std::getline(std::cin, row)) {
        Graph graph = graph6(row, order);
        ++generated;
        VertexSets incident{};
        if (!ordinary_incidence(graph, incident)) continue;
        ++ordinary;
        auto p = profile(graph, incident, compatible);
        if (p.baseline_failure) {
            ++baseline;
            std::cout << "baseline " << row << '\n';
        } else if (p.vulnerable) {
            ++vulnerable;
            std::cout << "vulnerable " << row << ' ' << p.vulnerable << '\n';
        }
    }
    if (!std::cin.eof()) throw std::runtime_error("failed to read graphs");
    std::cout << "totals " << generated << ' ' << ordinary << ' ' << baseline << ' ' << vulnerable << '\n';
}
