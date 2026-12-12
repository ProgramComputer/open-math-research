// Exact enumeration for one known graph with at most 63 edges and triangles.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = uint64_t;
constexpr int Width = 63;
struct Cache {
    Mask required = 0;
    int bound = -1;
};

std::array<Mask, Width> triangles, conflicts, through_edge;
std::array<Mask, Width> unmarkable, target;
std::array<Mask, Width> paid_triangles;
std::array<uint64_t, 22> counts{};
std::vector<Cache> failed(1U << 20);

int first(Mask bits) { return std::countr_zero(bits); }
int size(Mask bits) { return std::popcount(bits); }

bool can_cover(Mask required, int budget) {
    if (budget < 0) return false;
    if (!required) return true;
    if (!budget) return false;
    const auto key = (required * 11995408973635179863ULL) >> (64 - 20);
    const Cache previous = failed[key];
    if (previous.required == required && previous.bound >= budget) return false;

    // A greedy collection of pairwise edge-disjoint required triangles bounds
    // the size of any cover from below.
    Mask independent = required;
    int lower = 0;
    while (independent) {
        const int t = first(independent);
        if (++lower > budget) {
            failed[key] = {required, budget};
            return false;
        }
        independent &= ~conflicts[t];
    }
    const int t = first(required);
    std::array<Mask, 3> covered{};
    Mask bits = triangles[t];
    for (auto &group : covered) {
        group = required & through_edge[first(bits)];
        bits &= bits - 1;
    }
    std::sort(covered.begin(), covered.end(), [](Mask a, Mask b) {
        return size(a) > size(b);
    });
    for (unsigned i = 0; i < covered.size(); ++i) {
        bool dominated = false;
        for (unsigned j = 0; j < i; ++j)
            if ((covered[i] & ~covered[j]) == 0) dominated = true;
        if (!dominated && can_cover(required & ~covered[i], budget - 1)) return true;
    }
    failed[key] = {required, budget};
    return false;
}

bool visit(Mask candidates, int count, Mask mandatory, Mask need, Mask paid) {
    ++counts[count];
    if (count && can_cover(need & ~paid, 2 * count - size(mandatory))) {
        std::cout << "Counter-witness for the proposed obstruction at packing size "
                  << count << '\n';
        return true;
    }
    while (candidates) {
        const int t = first(candidates);
        candidates &= candidates - 1;
        if (visit(candidates & ~conflicts[t], count + 1, mandatory | unmarkable[t],
                  need | target[t], paid | paid_triangles[t])) {
            return true;
        }
    }
    return false;
}

int main() {
    int edge_count, triangle_count;
    Mask markable;
    if (!(std::cin >> edge_count >> triangle_count >> markable) ||
        edge_count <= 0 || edge_count > Width || triangle_count <= 0 ||
        triangle_count > Width || (markable >> edge_count)) return 2;
    for (int t = 0; t < triangle_count; ++t) {
        if (!(std::cin >> triangles[t]) || size(triangles[t]) != 3 ||
            (triangles[t] >> edge_count)) return 2;
        for (Mask remaining = triangles[t]; remaining; remaining &= remaining - 1)
            through_edge[first(remaining)] |= Mask{1} << t;
    }
    for (int t = 0; t < triangle_count; ++t) {
        unmarkable[t] = triangles[t] & ~markable;
        for (Mask remaining = triangles[t]; remaining; remaining &= remaining - 1) {
            const int e = first(remaining);
            conflicts[t] |= through_edge[e];
            if ((markable >> e) & 1)
                target[t] |= through_edge[e];
            else
                paid_triangles[t] |= through_edge[e];
        }
    }
    if (visit((Mask{1} << triangle_count) - 1, 0, 0, 0, 0)) return 1;
    for (int k = 0; k <= edge_count / 3; ++k)
        std::cout << k << ' ' << counts[k] << '\n';
}
