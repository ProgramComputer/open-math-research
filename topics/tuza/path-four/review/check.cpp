// Independent path-side census and core composition.
#include "../../code/private-matching-cost.hpp"
#include <iostream>

bool viable(int n, const std::array<Mask, 6> &graph, const Contacts &ct) {
  std::array<Mask, 12> adj{};
  auto add = [&](int a, int b) {
    adj[a] |= 1U << b;
    adj[b] |= 1U << a;
  };
  for (int i = 1; i < 6 + n; i++)
    add(0, i);
  for (int i = 2; i < 6; i++) {
    add(1, i);
    if (i < 5)
      add(i, i + 1);
  }
  for (int i = 0; i < n; i++) {
    for (int j = 0; j < i; j++)
      if (graph[i] >> j & 1U)
        add(6 + i, 6 + j);
    for (int c = 0; c < 4; c++)
      if (ct[c] >> i & 1U)
        add(6 + i, 2 + c);
  }
  // Check connectivity in the entire link at 0, with 0 itself excluded.
  Mask reached = 2;
  while (true) {
    Mask next = reached;
    for (Mask m = reached; m; m &= m - 1)
      next |= adj[std::countr_zero(m)];
    next &= ~1U;
    if (next == reached)
      break;
    reached = next;
  }
  if (reached != adj[0])
    return false;
  for (int b = 1; b < 6 + n; b++)
    for (int a = 0; a < b; a++)
      if (adj[a] >> b & 1U) {
        Mask common = adj[a] & adj[b];
        int d = std::popcount(common);
        if (d > 4 || (a == 0 && d < 2))
          return false;
        if (d == 4) {
          int e = 0;
          for (Mask m = common; m; m &= m - 1)
            e += std::popcount((m & (m - 1)) & adj[std::countr_zero(m)]);
          if (e >= 4)
            return false;
        }
      }
  return true;
}

int main() {
  int ng, ns, np;
  if (!(std::cin >> ng >> ns >> np) || ng < 1 || ns < 1 || np < 1)
    return 1;
  std::vector<Pair> singles(ns);
  std::vector<std::array<int, 3>> pairs(np);
  for (auto &[i, c] : singles)
    std::cin >> i >> c;
  for (auto &r : pairs)
    for (int &x : r)
      std::cin >> x;
  std::vector<Profile> frontier;
  int valid = 0, single = 0;
  for (int g = 0; g < ng; g++) {
    int n;
    std::cin >> n;
    if (n < 0 || n > 6)
      return 1;
    std::array<Mask, 6> adj{};
    for (int v = 0; v < n; v++)
      std::cin >> adj[v];
    PrivateCosts costs(n, adj);
    std::vector<Mask> small, large;
    for (Mask m = 0; m <= costs.full; m++) {
      if (std::popcount(m) <= 1)
        small.push_back(m);
      if (std::popcount(m) <= 2)
        large.push_back(m);
    }
    for (Mask a : large)
      for (Mask b : small)
        for (Mask c : small)
          for (Mask d : large) {
            Contacts ct = {a, b, c, d};
            if (!viable(n, adj, ct))
              continue;
            ++valid;
            Profile p = costs.profile(ct);
            if (std::any_of(singles.begin(), singles.end(), [&](auto q) {
                  return p[q.first] + q.second <= 0;
                })) {
              ++single;
              continue;
            }
            auto weaker = [](const Profile &lower, const Profile &upper) {
              for (int i = 0; i < 256; i++)
                if (lower[i] > upper[i])
                  return false;
              return true;
            };
            if (std::any_of(frontier.begin(), frontier.end(),
                            [&](const Profile &x) { return weaker(p, x); }))
              continue;
            std::erase_if(frontier,
                          [&](const Profile &x) { return weaker(x, p); });
            frontier.push_back(p);
          }
  }
  int worst = -99, failed = 0;
  for (const auto &a : frontier)
    for (const auto &b : frontier) {
      int best = 99;
      for (auto [i, j, k] : pairs)
        best = std::min(best, a[i] + b[j] + k);
      if (best > 0)
        ++failed;
      worst = std::max(worst, best);
    }
  std::cout << "{\"admissible\":" << valid << ",\"singleton\":" << single
            << ",\"remaining\":" << valid - single
            << ",\"full_coordinate_maxima\":" << frontier.size()
            << ",\"ordered_pairs\":" << frontier.size() * frontier.size()
            << ",\"worst_deficit\":" << worst << ",\"uncovered\":" << failed
            << "}\n";
  return (!std::cin || failed || frontier.empty()) ? 1 : 0;
}
