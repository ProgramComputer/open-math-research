// Enumerate a complete link of one center of the fully spiked K6 minus an edge.
// Matching and augmented cone reductions use the checked incidence/link.hpp.
#include "link.hpp"
#include <bit>
#include <cstdint>
#include <iostream>

int main() {
  using Mask = std::uint32_t;
  long total = 0;
  for (int both = 0; both <= 2; ++both) {
    for (int a = 0; a + both <= 2; ++a) {
      for (int b = a; b + both <= 2; ++b) {
        if (a + b + both > 3)
          continue;
        // 0..2 are the other three centers, 3,4 are the nonadjacent tips,
        // 5..7 their associated center-pair spikes, and 8..10 private slots.
        incidence::Graph core{};
        core.order = 11;
        auto join = [](auto &g, int x, int y) {
          g.neighbors[x] |= 1u << y;
          g.neighbors[y] |= 1u << x;
        };
        for (int i = 0; i < 3; ++i)
          for (int j = i + 1; j < 5; ++j)
            join(core, i, j);
        for (int i = 0; i < 3; ++i)
          join(core, i, 5 + i);
        int slot = 8;
        for (int i = 0; i < a; ++i)
          join(core, 3, slot++);
        for (int i = 0; i < b; ++i)
          join(core, 4, slot++);
        for (int i = 0; i < both; ++i) {
          join(core, 3, slot);
          join(core, 4, slot++);
        }
        for (Mask rim = 0; rim < (1u << 15); ++rim) {
          auto g = core;
          for (int x = 5, k = 0; x < 11; ++x)
            for (int y = x + 1; y < 11; ++y, ++k)
              if (rim & (1u << k))
                join(g, x, y);
          bool ok = true;
          for (int x = 0; x < 11 && ok; ++x) {
            Mask ns = g.neighbors[x];
            int d = std::popcount(ns);
            if (d == 1 || d > 5 || g.induced_edges(ns) > 5)
              ok = false;
            for (int y = 0; y < x; ++y)
              if (ns & (1u << y)) {
                Mask shared = ns & g.neighbors[y];
                int n = std::popcount(shared);
                if (n > 3 || n + g.induced_edges(shared) > 5)
                  ok = false;
              }
          }
          if (!ok || incidence::full_component_reduction(g, 0) ||
              incidence::augmented_full_component_reduction(g))
            continue;
          std::cout << 3 << ' ' << a << ' ' << b << ' ' << both << ' ' << rim
                    << '\n';
          ++total;
        }
      }
    }
  }
  if (total != 54596)
    return 1;
}
