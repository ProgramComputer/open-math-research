// Exact local costs for a fixed weighted family of interior packings and covers.
#include "../exterior-site.hpp"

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
        if (numerator >= denominator && !exclusion)
            throw std::runtime_error("averaged budget requires a singleton reduction");
        std::cout << numerator << ' ' << exclusion << '\n';
    }
}
