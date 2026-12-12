// Remove sites with an explicit single-center packing/cover from the link algorithm.
#include "link.hpp"
#include <array>
#include <iostream>

int main(int argc, char **argv) {
    if (argc > 2) return 3;
    const unsigned missing = argc == 2 ? std::stoul(argv[1]) : 519;
    using incidence::Graph;
    int mask;
    while (std::cin >> mask) {
        std::array<int, 5> parents{};
        for (auto &parent : parents)
            if (!(std::cin >> parent)) return 1;

        int active = 0;
        for (int parent : parents) active |= parent;
        int index = 0;
        for (int a = 0; a < 5; ++a)
            for (int b = a + 1; b < 5; ++b, ++index)
                if ((mask >> index) & 1) active |= (1 << a) | (1 << b);

        // Vertex 0 of the link is the other center. Vertices 1..5 are the tips.
        Graph link{6};
        auto join = [&](int a, int b) {
            link.neighbors[a] |= 1U << b;
            link.neighbors[b] |= 1U << a;
        };
        for (int a = 1; a <= 5; ++a) join(0, a);
        index = 0;
        for (int a = 1; a <= 5; ++a) {
            for (int b = a + 1; b <= 5; ++b, ++index) {
                if (!(missing >> index & 1U)) join(a, b);
            }
        }
        std::array<int, 5> label{};
        for (int a = 0; a < 5; ++a)
            if ((active >> a) & 1) label[a] = link.order++;
        for (int b = 0; b < 5; ++b)
            for (int a = 0; a < 5; ++a)
                if ((parents[b] >> a) & 1) join(1 + b, label[a]);
        index = 0;
        for (int a = 0; a < 5; ++a)
            for (int b = a + 1; b < 5; ++b, ++index)
                if ((mask >> index) & 1) join(label[a], label[b]);

        if (link.edges().size() >= 32) return 2;
        if (incidence::full_component_reduction(link, 0) ||
            incidence::augmented_full_component_reduction(link)) continue;
        std::cout << mask;
        for (int x : parents) std::cout << ' ' << x;
        std::cout << '\n';
    }
}
