// Exact boundary costs for the four-cycle reduction. The Python driver checks
// the core.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <set>
#include <vector>

using Mask = unsigned;
using Contacts = std::array<int, 4>;
using Profile = std::array<int, 256>;

struct PrivateGraph {
  int order;
  std::array<Mask, 6> adj{};
  std::array<int, 64> matching{};
  std::array<int, 64> forced{};

  Mask universe() const { return (1U << order) - 1; }

  void prepare() {
    for (Mask m = 1; m <= universe(); ++m) {
      int v = std::countr_zero(m);
      Mask rest = m & (m - 1);
      matching[m] = matching[rest];
      for (int w = 0; w < order; ++w)
        if ((rest & adj[v]) >> w & 1U)
          matching[m] = std::max(matching[m], 1 + matching[rest ^ (1U << w)]);
    }
    // For each private cover Q, the internal edges not hit by Q must belong to
    // M.
    for (Mask q = 0; q <= universe(); ++q) {
      Mask rem = universe() ^ q;
      forced[q] = 0;
      for (int v = 0; v < order; ++v)
        if (rem >> v & 1U) {
          int degree = std::popcount(adj[v] & rem);
          if (degree > 1) {
            forced[q] = -1;
            break;
          }
          if (degree == 1)
            forced[q] |= 1 << v;
        }
    }
  }

  bool admissible(const Contacts &contacts) const {
    Mask reached = 0;
    std::array<int, 6> contacts_at{};
    for (int b : contacts)
      if (b >= 0) {
        reached |= 1U << b;
        ++contacts_at[b];
      }
    for (int b = 0; b < order; ++b)
      if (std::popcount(adj[b]) + contacts_at[b] > 4)
        return false;
    for (int k = 0; k < order; ++k)
      for (int b = 0; b < order; ++b)
        if (reached >> b & 1U)
          reached |= adj[b];
    if (reached != universe())
      return false;

    std::array<Mask, 12> local{};
    auto edge = [&](int a, int b) {
      local[a] |= 1U << b;
      local[b] |= 1U << a;
    };
    edge(0, 1);
    for (int c = 0; c < 4; ++c) {
      edge(0, 2 + c);
      edge(1, 2 + c);
      edge(2 + c, 2 + (c + 1) % 4);
      if (contacts[c] >= 0)
        edge(2 + c, 6 + contacts[c]);
    }
    for (int b = 0; b < order; ++b) {
      edge(0, 6 + b);
      for (int d = b + 1; d < order; ++d)
        if (adj[b] >> d & 1U)
          edge(6 + b, 6 + d);
    }
    for (int a = 0; a < 6 + order; ++a)
      for (int b = a + 1; b < 6 + order; ++b) {
        if (!(local[a] >> b & 1U))
          continue;
        Mask common = local[a] & local[b];
        int size = std::popcount(common);
        if (size > 4 || (a == 0 && size < 2))
          return false;
        if (size == 4) {
          int degree_sum = 0;
          for (int c = 0; c < 6 + order; ++c)
            if (common >> c & 1U)
              degree_sum += std::popcount(local[c] & common);
          if (degree_sum > 8)
            return false;
        }
      }
    return true;
  }

  Profile profile(const Contacts &contacts) const {
    Profile costs;
    costs.fill(100);
    std::array<int, 16> endpoints{};
    for (Mask tips = 1; tips < 16; ++tips) {
      int b = contacts[std::countr_zero(tips)];
      int prior = endpoints[tips & (tips - 1)];
      endpoints[tips] =
          (b < 0 || prior < 0 || (prior >> b & 1)) ? -1 : prior | (1 << b);
    }
    for (Mask q = 0; q <= universe(); ++q) {
      if (forced[q] < 0)
        continue;
      Mask uncovered = 0;
      for (int c = 0; c < 4; ++c)
        if (contacts[c] >= 0 && !(q >> contacts[c] & 1U))
          uncovered |= 1U << c;
      for (Mask tips = 0; tips < 16; ++tips) {
        int contact_ends = endpoints[tips];
        if (contact_ends < 0 || (contact_ends & forced[q]))
          continue;
        Mask available = universe() ^ (contact_ends | forced[q]);
        int size = std::popcount(static_cast<Mask>(forced[q])) / 2 +
                   std::popcount(tips) + matching[available];
        int state = 16 * tips + (uncovered & ~tips);
        costs[state] = std::min(costs[state], std::popcount(q) - size);
      }
    }
    // Minimum over contact tips used and covered tips needed, both subsets of
    // the supplied masks.
    for (Mask bit = 1; bit < 256; bit <<= 1)
      for (Mask state = 0; state < 256; ++state)
        if (state & bit)
          costs[state] = std::min(costs[state], costs[state ^ bit]);
    Profile result;
    for (Mask state = 0; state < 256; ++state)
      result[state] = costs[state ^ 240U];
    return result;
  }
};

struct Remainder {
  PrivateGraph graph;
  int packed;
};
std::vector<Remainder> private_packings(const PrivateGraph &original) {
  std::vector<Remainder> remainders = {{original, 0}};
  std::set<std::array<Mask, 6>> seen{original.adj};
  for (int a = 0; a < original.order; ++a)
    for (int b = a + 1; b < original.order; ++b)
      for (int c = b + 1; c < original.order; ++c) {
        size_t size = remainders.size();
        for (size_t i = 0; i < size; ++i) {
          auto [g, packed] = remainders[i];
          if (!(g.adj[a] >> b & 1U) || !(g.adj[a] >> c & 1U) ||
              !(g.adj[b] >> c & 1U))
            continue;
          g.adj[a] ^= (1U << b) | (1U << c);
          g.adj[b] ^= (1U << a) | (1U << c);
          g.adj[c] ^= (1U << a) | (1U << b);
          if (seen.insert(g.adj).second) {
            g.prepare();
            remainders.push_back({g, packed + 1});
          }
        }
      }
  return remainders;
}

int main() {
  int ns, np, ng;
  if (!(std::cin >> ns >> np >> ng) || ns < 1 || np < 1 || ng < 1)
    return 1;
  std::vector<std::pair<int, int>> single(ns);
  for (auto &[state, cost] : single)
    std::cin >> state >> cost;
  std::vector<std::array<int, 3>> pairs(np);
  std::set<int> coordinates;
  for (auto &[a, b, cost] : pairs) {
    std::cin >> a >> b >> cost;
    coordinates.insert(a);
    coordinates.insert(b);
  }
  auto singleton = [&](const Profile &p) {
    return std::any_of(single.begin(), single.end(),
                       [&](auto t) { return p[t.first] + t.second <= 0; });
  };
  auto dominates = [&](const Profile &upper, const Profile &lower) {
    return std::all_of(coordinates.begin(), coordinates.end(),
                       [&](int i) { return upper[i] >= lower[i]; });
  };
  std::vector<Profile> frontier;
  int admissible = 0, ordinary = 0, augmented = 0;
  for (int gi = 0; gi < ng; ++gi) {
    PrivateGraph g{};
    std::cin >> g.order;
    if (g.order < 0 || g.order > 6)
      return 1;
    for (int i = 0; i < g.order; ++i)
      std::cin >> g.adj[i];
    g.prepare();
    auto variants = private_packings(g);
    Contacts ct;
    for (ct[0] = -1; ct[0] < g.order; ++ct[0])
      for (ct[1] = -1; ct[1] < g.order; ++ct[1])
        for (ct[2] = -1; ct[2] < g.order; ++ct[2])
          for (ct[3] = -1; ct[3] < g.order; ++ct[3]) {
            if (!g.admissible(ct))
              continue;
            ++admissible;
            Profile p = g.profile(ct);
            if (singleton(p)) {
              ++ordinary;
              continue;
            }
            for (const auto &[h, k] : variants)
              if (k > 0) {
                Profile q = h.profile(ct);
                for (int i = 0; i < 256; ++i)
                  p[i] = std::min(p[i], k + q[i]);
              }
            if (singleton(p)) {
              ++augmented;
              continue;
            }
            if (std::any_of(frontier.begin(), frontier.end(),
                            [&](const auto &v) { return dominates(v, p); }))
              continue;
            std::erase_if(frontier,
                          [&](const auto &v) { return dominates(p, v); });
            frontier.push_back(p);
          }
  }
  if (!std::cin)
    return 1;
  int worst = -100, misses = 0;
  for (const auto &p : frontier)
    for (const auto &q : frontier) {
      int best = 100;
      for (auto [a, b, k] : pairs)
        best = std::min(best, k + p[a] + q[b]);
      worst = std::max(worst, best);
      if (best > 0)
        ++misses;
    }
  std::cout << "{\"side_patterns\":" << admissible
            << ",\"ordinary_singleton\":" << ordinary
            << ",\"additional_singleton\":" << augmented
            << ",\"remaining\":" << admissible - ordinary - augmented
            << ",\"core_templates\":" << np
            << ",\"coordinates\":" << coordinates.size()
            << ",\"frontier\":" << frontier.size()
            << ",\"ordered_pairs\":" << frontier.size() * frontier.size()
            << ",\"worst_deficit\":" << worst
            << ",\"uncovered_ordered_pairs\":" << misses << "}\n";
  return misses ? 1 : 0;
}
