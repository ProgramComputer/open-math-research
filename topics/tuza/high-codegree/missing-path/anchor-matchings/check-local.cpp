// Input is the six lower bounds, the six upper bounds, and a list of
// (occupied spokes, selected spokes, old deficit) triples. Output counts all
// degree-bounded representatives and those outside the supplied certificates.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <vector>

using Mask = unsigned;

struct Signature {
    Mask occupied;
    Mask selected;
    int deficit;
};

struct NewNeighbors {
    std::array<Mask, 3> anchors{};
    std::array<Mask, 3> private_neighbors{};

    // Every branch accounts for the first remaining private vertex. It can
    // be unmatched, matched to a free anchor, or matched to another private
    // vertex. A selected rim contributes one unit of saving, an uncovered
    // rim contributes two.
    bool matching_saves(Mask remaining, Mask free_anchors, Mask selected_private,
                        Mask selected_anchors, int needed) const {
        if (needed <= 0) return true;
        if (2 * std::popcount(remaining) < needed) return false;

        const unsigned i = std::countr_zero(remaining);
        const Mask vertex = 1U << i;
        const Mask others = remaining ^ vertex;
        if (matching_saves(others, free_anchors, selected_private, selected_anchors, needed)) return true;
        for (Mask options = free_anchors & anchors[i]; options; options &= options - 1) {
            const Mask anchor = options & -options;
            const bool uncovered = !(selected_private & vertex) && !(selected_anchors & anchor);
            if (matching_saves(others, free_anchors ^ anchor, selected_private,
                               selected_anchors, needed - 1 - uncovered)) return true;
        }
        for (Mask options = others & private_neighbors[i]; options; options &= options - 1) {
            const Mask neighbor = options & -options;
            const bool uncovered = !(selected_private & (vertex | neighbor));
            if (matching_saves(others ^ neighbor, free_anchors, selected_private,
                               selected_anchors, needed - 1 - uncovered)) return true;
        }
        return false;
    }

    bool covered(const Signature& signature) const {
        Mask active = 0;
        for (unsigned i = 0; i < 3; ++i) {
            if (anchors[i] || private_neighbors[i]) active |= 1U << i;
        }
        for (Mask chosen = active;; chosen = (chosen - 1) & active) {
            int deficit = signature.deficit + std::popcount(chosen);
            int private_ends = 0;
            for (unsigned i = 0; i < 3; ++i) {
                if (!(chosen & (1U << i))) {
                    deficit += std::popcount(anchors[i] & ~signature.selected);
                    private_ends += std::popcount(private_neighbors[i] & ~chosen);
                }
            }
            deficit += private_ends / 2;
            if (matching_saves(active, 63U ^ signature.occupied, chosen, signature.selected, deficit)) return true;
            if (!chosen) return false;
        }
    }

    bool legal_anchor_degrees(const std::array<int, 6>& lower, const std::array<int, 6>& upper) const {
        for (unsigned j = 0; j < 6; ++j) {
            int degree = 0;
            for (Mask row : anchors) degree += (row >> j) & 1U;
            if (degree < lower[j] || degree > upper[j]) return false;
        }
        return true;
    }

    void set_private_edges(Mask graph) {
        private_neighbors.fill(0);
        unsigned edge = 0;
        for (unsigned i = 0; i < 3; ++i) {
            for (unsigned j = i + 1; j < 3; ++j, ++edge) {
                if (graph & (1U << edge)) {
                    private_neighbors[i] |= 1U << j;
                    private_neighbors[j] |= 1U << i;
                }
            }
        }
    }

    bool legal_private_degrees() const {
        for (unsigned i = 0; i < 3; ++i) {
            const int degree = std::popcount(anchors[i]) + std::popcount(private_neighbors[i]);
            // Zero is an unused slot. Present vertices require two through five.
            if (degree == 1 || degree > 5) return false;
        }
        return true;
    }
};

int main() {
    std::array<int, 6> lower{}, upper{};
    for (int& value : lower) if (!(std::cin >> value)) return 1;
    for (int& value : upper) if (!(std::cin >> value)) return 1;
    std::vector<Signature> proof;
    Signature item{};
    while (std::cin >> item.occupied >> item.selected >> item.deficit) proof.push_back(item);
    if (!std::cin.eof() || proof.empty()) return 1;
    std::sort(proof.begin(), proof.end(), [](auto a, auto b) { return a.deficit < b.deficit; });

    NewNeighbors site;
    int total = 0;
    int uncovered = 0;
    // A permutation sorts any three attachment rows. All eight possible
    // internal graphs are retained, including when two sorted rows agree.
    for (site.anchors[0] = 0; site.anchors[0] < 64; ++site.anchors[0]) {
        for (site.anchors[1] = site.anchors[0]; site.anchors[1] < 64; ++site.anchors[1]) {
            for (site.anchors[2] = site.anchors[1]; site.anchors[2] < 64; ++site.anchors[2]) {
                if (!site.legal_anchor_degrees(lower, upper)) continue;
                for (Mask internal = 0; internal < 8; ++internal) {
                    site.set_private_edges(internal);
                    if (!site.legal_private_degrees()) continue;
                    ++total;
                    if (std::none_of(proof.begin(), proof.end(), [&](auto s) { return site.covered(s); })) {
                        ++uncovered;
                    }
                }
            }
        }
    }
    std::cout << total << ' ' << uncovered << '\n';
}
