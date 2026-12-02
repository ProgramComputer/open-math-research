// Enumerate one endpoint of a clique edge with an exterior triangle.
#include "../code/private-matching-cost.hpp"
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
    if (i < 4)
      add(i, i + 1);
  }
  add(2, 4);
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
  int graph_count, single_count, boundary;
  if (!(std::cin >> graph_count >> single_count >> boundary) ||
      graph_count < 1 || single_count < 1 || boundary < 0 || boundary >= 256)
    return 1;
  std::vector<Pair> singles(single_count);
  for (auto &[state, cost] : singles)
    if (!(std::cin >> state >> cost) || state < 0 || state >= 256)
      return 1;
  int admissible = 0, singleton = 0, failed = 0, worst = -100;
  for (int g = 0; g < graph_count; ++g) {
    int n;
    if (!(std::cin >> n) || n < 0 || n > 6)
      return 1;
    std::array<Mask, 6> graph{};
    for (int i = 0; i < n; ++i)
      if (!(std::cin >> graph[i]))
        return 1;
    PrivateCosts costs(n, graph);
    std::vector<Mask> clique_contacts, spike_contacts;
    for (Mask contact = 0; contact <= costs.full; ++contact) {
      int count = std::popcount(contact);
      if (count <= 1)
        clique_contacts.push_back(contact);
      if (count <= 3)
        spike_contacts.push_back(contact);
    }
    for (Mask a : clique_contacts)
      for (Mask b : clique_contacts)
        for (Mask c : clique_contacts) {
          if (std::popcount(a | b | c) < 2 || (a & b) || (b & c) || (c & a))
            continue;
          for (Mask d : spike_contacts) {
            Contacts contacts = {a, b, c, d};
            if (!viable(n, graph, contacts))
              continue;
            ++admissible;
            auto profile = costs.profile(contacts);
            if (std::any_of(singles.begin(), singles.end(), [&](Pair row) {
                  return profile[row.first] + row.second <= 0;
                })) {
              ++singleton;
            } else {
              worst = std::max(worst, profile[boundary]);
              if (profile[boundary] > 0)
                ++failed;
            }
          }
        }
  }
  std::cout << "{\"admissible\":" << admissible
            << ",\"singleton\":" << singleton
            << ",\"remaining\":" << admissible - singleton
            << ",\"worst_remaining_cost\":" << worst
            << ",\"uncovered\":" << failed << "}\n";
  return failed || singleton == admissible;
}
