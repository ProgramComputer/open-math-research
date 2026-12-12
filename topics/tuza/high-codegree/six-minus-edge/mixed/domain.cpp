// Enumerate a complete link of one center of the K6 minus an edge.
// Matching and augmented cone reductions use the checked incidence/link.hpp.
#include "center-link.hpp"
#include <bit>
#include <cstdint>
#include <iostream>

int main(int argc, char **argv) {
  if (argc != 2)
    return 1;
  int spikes = std::stoi(argv[1]);
  if (spikes < 0 || spikes > 3)
    return 1;
  using Mask = std::uint32_t;
  for (int both = 0; both <= 2; ++both) {
    for (int a = 0; a + both <= 2; ++a) {
      for (int b = a; b + both <= 2; ++b) {
        if (spikes + a + b + both > 6)
          continue;
        // 0..2 are the other three centers, 3,4 are the nonadjacent tips,
        // 5..10 are the spikes first and then the private slots.
        for (Mask rim = 0; rim < (1u << 15); ++rim) {
          auto g = center_link(spikes, a, b, both, rim);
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
          std::cout << spikes << ' ' << a << ' ' << b << ' ' << both << ' '
                    << rim << '\n';
        }
      }
    }
  }
}
