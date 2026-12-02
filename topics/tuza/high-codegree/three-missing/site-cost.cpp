// Exact local costs for a fixed weighted family of interior packings and covers.
#include "../../book-four-eleven/incidence/link.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using Mask = unsigned;
using PriceTable = std::array<std::array<int, 32>, 32>;
int size(Mask mask) { return std::popcount(mask); }

struct ExteriorGeometry {
    std::array<Mask, 10> ends{};
    std::array<Mask, 32> incident{};
    std::vector<Mask> triangles;
    ExteriorGeometry() {
        Mask edge[5][5]{};
        unsigned k = 0;
        for (unsigned a = 0; a < 5; ++a) {
            for (unsigned b = a + 1; b < 5; ++b) {
                ends[k] = (1U << a) | (1U << b);
                edge[a][b] = 1U << k++;
            }
        }
        for (unsigned a = 0; a < 5; ++a)
            for (unsigned b = a + 1; b < 5; ++b)
                for (unsigned c = b + 1; c < 5; ++c)
                    triangles.push_back(edge[a][b] | edge[a][c] | edge[b][c]);
        for (Mask q = 0; q < 32; ++q)
            for (unsigned e = 0; e < ends.size(); ++e)
                if (q & ends[e]) incident[q] |= 1U << e;
    }
};

struct ExteriorCosts {
    PriceTable full{};
    std::array<int, 32> matching_number{};
    ExteriorCosts(const ExteriorGeometry &geometry, Mask graph) {
        for (auto &row : full) row.fill(99);
        std::vector<Mask> packings{0};
        for (Mask t : geometry.triangles) if ((graph & t) == t) {
            auto count = packings.size();
            for (std::size_t i = 0; i < count; ++i)
                if (!(packings[i] & t)) packings.push_back(packings[i] | t);
        }
        for (Mask packed : packings) {
            std::vector<std::pair<Mask, Mask>> matchings{{0, 0}};
            for (unsigned e = 0; e < geometry.ends.size(); ++e) {
                if (!((graph ^ packed) & (1U << e))) continue;
                auto count = matchings.size();
                for (std::size_t j = 0; j < count; ++j) {
                    auto [edges, ends] = matchings[j];
                    if (!(ends & geometry.ends[e]))
                        matchings.emplace_back(edges | (1U << e), ends | geometry.ends[e]);
                }
            }
            for (auto [edges, ends] : matchings) {
                for (Mask q = 0; q < 32; ++q) {
                    if (!packed && !(ends & ~q))
                        matching_number[q] = std::max(matching_number[q], size(edges));
                    if ((graph ^ packed ^ edges) & ~geometry.incident[q]) continue;
                    int cost = size(q) + size(packed) / 3 - size(edges);
                    full[ends][q] = std::min(full[ends][q], cost);
                }
            }
        }
        // A matching can use any subset of the available exterior spokes.
        // A chosen spoke set may be any superset of the required set.
        for (Mask bit = 1; bit < 32; bit <<= 1)
            for (Mask f = 0; f < 32; ++f)
                for (Mask q = 0; q < 32; ++q) {
                    if (f & bit) full[f][q] = std::min(full[f][q], full[f ^ bit][q]);
                    if (!(q & bit)) full[f][q] = std::min(full[f][q], full[f][q | bit]);
                }
    }
};

struct Term { Mask free_tips, unselected_tips; int weight; };

// Each entry of chosen is either zero or the one exterior spoke consumed by
// a packed contact at that tip. Distinct chosen tips use distinct parents.
void add_choices(const std::vector<Mask> &parents, const std::vector<Term> &terms,
                 const ExteriorCosts &external, unsigned tip, Mask vertices, Mask tips,
                 std::vector<Mask> &chosen, std::vector<int> &costs) {
    if (tip < parents.size()) {
        chosen[tip] = 0;
        add_choices(parents, terms, external, tip + 1, vertices, tips, chosen, costs);
        for (Mask options = parents[tip] & ~vertices; options; options &= options - 1) {
            Mask p = options & -options;
            chosen[tip] = p;
            add_choices(parents, terms, external, tip + 1, vertices | p, tips | (1U << tip), chosen, costs);
        }
        return;
    }
    for (std::size_t j = 0; j < terms.size(); ++j) {
        const auto &term = terms[j];
        if (tips & ~term.free_tips) continue;
        Mask required = 0;
        for (unsigned b = 0; b < parents.size(); ++b)
            if (term.unselected_tips & (1U << b))
                required |= parents[b] & ~chosen[b];
        int partial = size(required | vertices) - external.matching_number[required & ~vertices];
        int delta = std::min(external.full[31U ^ vertices][required], partial) - size(vertices);
        costs[j] = std::min(costs[j], delta);
    }
}

int singleton(unsigned centers, Mask missing, Mask exterior_graph,
              const std::vector<Mask> &parents, const ExteriorGeometry &geometry) {
    incidence::Graph link{};
    link.order = 6;
    auto join = [&](unsigned a, unsigned b) {
        link.neighbors[a] |= 1U << b;
        link.neighbors[b] |= 1U << a;
    };
    for (unsigned a = 0; a < centers - 1; ++a)
        for (unsigned b = a + 1; b < 6; ++b) join(a,b);
    unsigned e = 0;
    for (unsigned a = 0; a < parents.size(); ++a)
        for (unsigned b = a+1; b < parents.size(); ++b, ++e)
            if (!(missing & (1U << e))) join(centers - 1 + a, centers - 1 + b);
    Mask active = 0;
    for (Mask p : parents) active |= p;
    for (unsigned j = 0; j < 10; ++j)
        if (exterior_graph & (1U << j)) active |= geometry.ends[j];
    std::array<unsigned, 5> position{};
    for (unsigned a = 0; a < 5; ++a)
        if (active & (1U << a)) position[a] = link.order++;
    for (unsigned b = 0; b < parents.size(); ++b)
        for (unsigned a = 0; a < 5; ++a)
            if (parents[b] & (1U << a)) join(centers - 1 + b, position[a]);
    e = 0;
    for (unsigned a = 0; a < 5; ++a)
        for (unsigned b = a + 1; b < 5; ++b, ++e)
            if (exterior_graph & (1U << e)) join(position[a], position[b]);
    if (link.edges().size() >= 32) throw std::runtime_error("singleton link mask overflow");
    if (incidence::full_component_reduction(link, 0)) return 1;
    if (incidence::augmented_full_component_reduction(link)) return 2;
    throw std::runtime_error("site exceeds averaged budget and has no singleton certificate");
}

int main() {
    unsigned centers, missing, count;
    int denominator, base;
    if (!(std::cin >> centers >> missing >> denominator >> base >> count)) return 1;
    if (centers < 2 || centers > 4 || denominator <= 0 || !count) return 1;
    std::vector<Term> terms(count);
    for (auto &t : terms)
        if (!(std::cin >> t.free_tips >> t.unselected_tips >> t.weight) || t.weight < 1)
            return 1;
    ExteriorGeometry geometry;
    std::map<Mask, ExteriorCosts> graphs;
    Mask graph;
    while (std::cin >> graph) {
        if (graph >= (1U << 10)) return 1;
        std::vector<Mask> parents(7 - centers);
        for (auto &p : parents) if (!(std::cin >> p) || p >= 32U) return 1;
        auto it = graphs.try_emplace(graph, geometry, graph).first;
        std::vector<Mask> chosen(parents.size());
        std::vector<int> costs(terms.size(),99);
        add_choices(parents, terms, it->second, 0, 0, 0, chosen, costs);
        int numerator = base;
        for (std::size_t j = 0; j < costs.size(); ++j) numerator += terms[j].weight * costs[j];
        int exclusion = numerator < denominator ? 0 : singleton(centers, missing, graph, parents, geometry);
        std::cout << numerator << ' ' << exclusion << '\n';
    }
}
