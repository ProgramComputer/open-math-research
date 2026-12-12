// Independent decision on the encoded triangles. Include/exclude recursion enumerates packings.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using Bits = std::uint64_t;
struct Triangle {
    Bits edges, incompatible, require, discharge;
    int credit;
};
std::vector<Triangle> triangles;
std::vector<Bits> incident;
std::uint64_t checked = 0;

bool cover(Bits todo, int budget) {
    if (!todo) return budget >= 0;
    if (budget <= 0) return false;
    // A greedy packing gives a lower bound on the number of remaining cover edges.
    Bits test = todo;
    for (int i = 0; test; ++i) {
        if (i == budget) return false;
        test &= ~triangles[std::bit_width(test) - 1].incompatible;
    }
    const Bits choices = triangles[std::bit_width(todo) - 1].edges;
    for (Bits b = choices; b; b &= b - 1)
        if (cover(todo & ~incident[std::countr_zero(b)], budget - 1)) return true;
    return false;
}

bool any_packing(Bits candidates, Bits required, Bits paid, int credit, bool nonempty) {
    if (!candidates) {
        if (!nonempty) return false;
        ++checked;
        return cover(required & ~paid, credit);
    }
    const int j = std::bit_width(candidates) - 1;
    const auto &t = triangles[j];
    return any_packing(candidates & ~(Bits{1} << j), required, paid, credit, nonempty)
        || any_packing(candidates & ~t.incompatible, required | t.require,
                       paid | t.discharge, credit + t.credit, true);
}

int main() {
    int edges, n;
    Bits marks;
    if (!(std::cin >> edges >> n >> marks) || edges < 1 || edges > 63 || n < 1 || n > 63) return 2;
    incident.resize(edges);
    triangles.resize(n);
    for (int i = 0; i < n; ++i) {
        auto &t = triangles[i];
        if (!(std::cin >> t.edges) || std::popcount(t.edges) != 3 || t.edges >> edges) return 2;
        for (int e = 0; e < edges; ++e)
            if ((t.edges >> e) & 1) incident[e] |= Bits{1} << i;
        t.credit = 2 - std::popcount(t.edges & ~marks);
    }
    for (auto &t : triangles) {
        for (int e = 0; e < edges; ++e) {
            if (!((t.edges >> e) & 1)) continue;
            t.incompatible |= incident[e];
            if ((marks >> e) & 1) t.require |= incident[e];
            else t.discharge |= incident[e];
        }
    }
    if (any_packing((Bits{1} << n) - 1, 0, 0, 0, false)) return 1;
    std::cout << checked << " nonempty packings, no admissible cover\n";
}
