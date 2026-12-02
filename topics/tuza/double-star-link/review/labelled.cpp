// Independent labelled completion and matching-first WKE check.
#include <array>
#include <bit>
#include <iostream>
using Mask = unsigned;
using Graph = std::array<Mask, 11>;

void add(Graph &g, int a, int b) {
  g[a] |= 1U << b;
  g[b] |= 1U << a;
}

bool has_cover(const Graph &g, Mask active, int budget) {
  for (Mask m = active; m; m &= m - 1) {
    int v = std::countr_zero(m);
    Mask neighbors = active & g[v];
    if (neighbors) {
      if (!budget)
        return false;
      // Either endpoint of this still-uncovered edge can be chosen.
      Mask partner = neighbors & -neighbors;
      return has_cover(g, active ^ (1U << v), budget - 1) ||
             has_cover(g, active ^ partner, budget - 1);
    }
  }
  return true;
}

bool matching(Graph &residual, Mask all, Mask available, int size, int target) {
  if (size == target)
    return has_cover(residual, all, size);
  if (size + std::popcount(available) / 2 < target)
    return false;
  int v = std::countr_zero(available);
  Mask next = available ^ (1U << v);
  for (Mask partners = next & residual[v]; partners; partners &= partners - 1) {
    int w = std::countr_zero(partners);
    residual[v] ^= 1U << w;
    residual[w] ^= 1U << v;
    bool success = matching(residual, all, next ^ (1U << w), size + 1, target);
    add(residual, v, w);
    if (success)
      return true;
  }
  return matching(residual, all, next, size, target);
}

int main() {
  int total = 0;
  for (int k = 0; k <= 3; ++k) {
    int n = 8 + k, valid = 0;
    Graph core{};
    add(core, 0, 1);
    for (int i = 2; i < 8; ++i)
      add(core, i < 5 ? 0 : 1, i);
    // Bits enumerate the six leaf contacts at each extra vertex, followed by
    // every possible edge between extras. No automorphism quotient is used.
    int slots = 6 * k + k * (k - 1) / 2;
    for (Mask mask = 0; mask < (1U << slots); ++mask) {
      auto g = core;
      int bit = 0;
      for (int x = 8; x < n; ++x)
        for (int j = 2; j < 8; ++j, ++bit)
          if (mask >> bit & 1U)
            add(g, x, j);
      for (int x = 8; x < n; ++x)
        for (int y = 8; y < x; ++y, ++bit)
          if (mask >> bit & 1U)
            add(g, x, y);
      bool feasible = true;
      for (int i = 0; i < n; ++i) {
        int d = std::popcount(g[i]);
        if (d < 2 || d > 4)
          feasible = false;
      }
      if (!feasible)
        continue;
      ++valid;
      Mask all = (1U << n) - 1;
      bool wke = false;
      for (int size = n / 2; size >= 0 && !wke; --size)
        wke = matching(g, all, all, 0, size);
      if (!wke) {
        std::cerr << "Uncovered completion " << k << " " << mask << "\n";
        return 1;
      }
    }
    std::cout << "extra=" << k << " labelled=" << valid << "\n";
    total += valid;
  }
  return total != 115855;
}
