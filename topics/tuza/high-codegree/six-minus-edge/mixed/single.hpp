// The 28 single-spike sites outside the price ceilings use one of three
// explicit reductions on a complete center link.
#pragma once
#include "center-link.hpp"
#include <array>
#include <cstdint>

namespace single {
inline bool reduces(const incidence::Graph &link) {
  constexpr unsigned paid_spokes = (1u << 0) | (1u << 3) | (1u << 4);
  for (int private_vertex : {6, 7, 8}) {
    std::array<incidence::Edge, 3> rims{{{1, 2}, {0, 3}, {4, private_vertex}}};
    std::array<unsigned, 11> paid_rims{};
    unsigned spent = 0;
    bool valid = true;
    for (auto [v, w] : rims) {
      unsigned ends = (1u << v) | (1u << w);
      if (!(link.neighbors[v] & (1u << w)) || (spent & ends))
        valid = false;
      spent |= ends;
      paid_rims[v] |= 1u << w;
      paid_rims[w] |= 1u << v;
    }
    for (int v = 0; v < 11; v++)
      if ((spent & ~paid_spokes & (1u << v)) &&
          (link.neighbors[v] & ~paid_spokes & ~paid_rims[v]))
        valid = false;
    // The three cones have distinct spokes and paid rims. The three paid
    // spokes exist as endpoints of those rims, giving exactly six purchases.
    if (valid)
      return true;
  }
  return false;
}
} // namespace single
