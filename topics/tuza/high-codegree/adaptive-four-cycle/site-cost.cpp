// Compute the full table of actual star costs at a center of K7 minus C4.
#include "../exterior-site.hpp"

constexpr int tip_count = 4;
constexpr int states = 1 << tip_count;
using Parents = std::array<Mask, tip_count>;
using Costs = std::array<int, states * states>;

// Enumerate a matching of unused tip spokes to distinct, unspent exterior spokes.
void contacts(unsigned tip, const Parents &parents, Parents &chosen, Mask tips, Mask spent,
              const ExteriorCosts &external, int charge, Costs &result) {
    if (tip < tip_count) {
        chosen[tip] = 0;
        contacts(tip+1, parents, chosen, tips, spent, external, charge, result);
        for (Mask options = parents[tip] & ~spent; options; options &= options - 1) {
            Mask vertex = options & -options;
            chosen[tip] = vertex;
            contacts(tip+1, parents, chosen, tips | (1U<<tip), spent | vertex,
                     external, charge, result);
        }
        return;
    }
    for (Mask unselected = 0; unselected < states; ++unselected) {
        Mask required = 0;
        for (unsigned b = 0; b < tip_count; ++b)
            if (unselected & (1U<<b)) required |= parents[b] & ~chosen[b];
        int partial = size(spent | required) - external.matching_number[required & ~spent];
        int full = external.full[31U ^ spent][required];
        int &best = result[states*tips + unselected];
        best = std::min(best, charge - size(spent) + std::min(full,partial));
    }
}

class Evaluator {
public:
    explicit Evaluator(const ExteriorGeometry &geometry) : geometry_(geometry) {}

    Costs prices(Mask graph, Parents parents) {
        Costs result;
        result.fill(99);
        tip_triangles(0, graph, parents, 0, result);
        // A matching using fewer than all available tip spokes is permitted.
        for (Mask bit = 1; bit < states; bit <<= 1)
            for (Mask free = 0; free < states; ++free) if (free & bit)
                for (Mask q = 0; q < states; ++q) {
                    int &value = result[states*free+q];
                    value = std::min(value, result[states*(free^bit)+q]);
                }
        return result;
    }

private:
    const ExteriorGeometry &geometry_;
    std::map<Mask, ExteriorCosts> cache_;

    // Each tip has at most two parents. A chosen triangle selects all three
    // of its edges, leaving one net cover charge and no remaining contact at that tip.
    void tip_triangles(unsigned tip, Mask graph, Parents &parents, int charge, Costs &result) {
        if (tip == tip_count) {
            auto it = cache_.try_emplace(graph, geometry_, graph).first;
            Parents chosen{};
            contacts(0, parents, chosen, 0, 0, it->second, charge, result);
            return;
        }
        tip_triangles(tip+1, graph, parents, charge, result);
        Mask pair = parents[tip];
        if (size(pair) != 2) return;
        for (unsigned e = 0; e < geometry_.ends.size(); ++e) {
            if (geometry_.ends[e] != pair || !(graph & (1U<<e))) continue;
            parents[tip] = 0;
            tip_triangles(tip+1, graph ^ (1U<<e), parents, charge+1, result);
            parents[tip] = pair;
        }
    }
};

int main() {
    ExteriorGeometry geometry;
    Evaluator evaluator(geometry);
    Mask graph;
    while (std::cin >> graph) {
        if (graph >= (1U<<10)) return 1;
        Parents parents{};
        for (Mask &p : parents)
            if (!(std::cin >> p) || p >= 32 || size(p) > 2) return 1;
        // The missing tip pairs are 01,03,12,23 in lexicographic edge order.
        int removed = singleton(3,45,graph,{parents.begin(),parents.end()},geometry);
        std::cout << removed;
        if (!removed)
            for (int cost : evaluator.prices(graph,parents)) std::cout << ' ' << cost;
        std::cout << '\n';
    }
}
