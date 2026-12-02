// Compute side costs with triangles on private vertices or one boundary tip.
#include "../code/private-matching-cost.hpp"
#include <compare>
#include <iostream>
#include <set>

struct Side {
  std::array<Mask, 6> graph{};
  Contacts contacts{};
  auto operator<=>(const Side &) const = default;
};

int main() {
  int count;
  if (!(std::cin >> count) || count < 1)
    return 1;
  for (int row = 0; row < count; ++row) {
    int n;
    if (!(std::cin >> n) || n < 0 || n > 6)
      return 1;
    Side side;
    for (int i = 0; i < n; ++i)
      if (!(std::cin >> side.graph[i]))
        return 1;
    for (auto &m : side.contacts)
      if (!(std::cin >> m))
        return 1;
    std::vector<std::array<int, 3>> triangles;
    for (int a = 0; a < n; ++a)
      for (int b = a + 1; b < n; ++b) {
        if (!(side.graph[a] & (1U << b)))
          continue;
        for (int c = b + 1; c < n; ++c)
          if ((side.graph[a] & side.graph[b]) >> c & 1U)
            triangles.push_back({a, b, c});
        for (int c = 0; c < 4; ++c)
          if ((side.contacts[c] >> a & 1U) && (side.contacts[c] >> b & 1U))
            triangles.push_back({a, b, n + c});
      }
    // Enumerate residual graphs after every edge-disjoint packing.
    std::vector<std::pair<Side, int>> states{{side, 0}};
    std::set<Side> seen{side};
    for (auto [a, b, c] : triangles) {
      auto end = states.size();
      for (std::size_t j = 0; j < end; ++j) {
        auto [h, packed] = states[j];
        if (!(h.graph[a] >> b & 1U))
          continue;
        if (c < n) {
          if (!((h.graph[a] & h.graph[b]) >> c & 1U))
            continue;
          h.graph[a] ^= 1U << c;
          h.graph[b] ^= 1U << c;
          h.graph[c] ^= (1U << a) | (1U << b);
        } else {
          Mask both = (1U << a) | (1U << b);
          if ((h.contacts[c - n] & both) != both)
            continue;
          h.contacts[c - n] ^= both;
        }
        h.graph[a] ^= 1U << b;
        h.graph[b] ^= 1U << a;
        if (seen.insert(h).second)
          states.emplace_back(h, packed + 1);
      }
    }
    Profile best;
    best.fill(100);
    for (const auto &[h, packed] : states) {
      // Further wholly private triangles allowed by this optimizer are
      // disjoint from the ones already removed.
      PrivateCosts private_costs(n, h.graph);
      auto prices = private_costs.profile(h.contacts);
      for (int i = 0; i < 256; ++i)
        best[i] = std::min(best[i], packed + prices[i]);
    }
    for (int x : best)
      std::cout << x << ' ';
    std::cout << '\n';
  }
}
