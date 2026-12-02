// Exact private-side boundary costs for a central triangle joined to three
// leaves.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <set>
#include <vector>

using Mask = unsigned;
using Profile = std::array<int, 64>;
using Contacts = std::array<Mask, 3>;

struct PrivateGraph {
  int order{};
  std::array<Mask, 6> neighbors{};
  std::array<int, 64> required{}, matching{};
  Mask vertices() const { return (1U << order) - 1; }

  void prepare() {
    for (Mask m = 1; m <= vertices(); ++m) {
      int v = std::countr_zero(m);
      Mask rest = m & (m - 1);
      matching[m] = matching[rest];
      for (Mask opt = neighbors[v] & rest; opt; opt &= opt - 1)
        matching[m] = std::max(matching[m], 1 + matching[rest ^ (opt & -opt)]);
    }
    for (Mask q = 0; q <= vertices(); ++q) {
      required[q] = 0;
      Mask remaining = vertices() ^ q;
      for (Mask v = remaining; v; v &= v - 1) {
        int degree = std::popcount(neighbors[std::countr_zero(v)] & remaining);
        if (degree > 1) {
          required[q] = -1;
          break;
        }
        if (degree)
          required[q] |= v & -v;
      }
    }
  }
};

struct Remainder {
  PrivateGraph graph;
  int packed;
};
std::vector<Remainder> private_packings(const PrivateGraph &original) {
  std::vector<Remainder> rows = {{original, 0}};
  std::set<std::array<Mask, 6>> seen = {original.neighbors};
  for (int a = 0; a < original.order; ++a)
    for (int b = a + 1; b < original.order; ++b)
      for (int c = b + 1; c < original.order; ++c) {
        auto size = rows.size();
        for (size_t i = 0; i < size; ++i) {
          auto [graph, packed] = rows[i];
          auto &adj = graph.neighbors;
          if (!(adj[a] >> b & 1U) || !(adj[a] & adj[b] & (1U << c)))
            continue;
          adj[a] ^= (1U << b) | (1U << c);
          adj[b] ^= (1U << a) | (1U << c);
          adj[c] ^= (1U << a) | (1U << b);
          if (seen.insert(adj).second) {
            graph.prepare();
            rows.push_back({graph, packed + 1});
          }
        }
      }
  return rows;
}

bool admissible(const PrivateGraph &g, const Contacts &contacts) {
  Mask reached = contacts[0] | contacts[1] | contacts[2];
  for (int round = 0; round < g.order; ++round)
    for (int v = 0; v < g.order; ++v)
      if (reached >> v & 1U)
        reached |= g.neighbors[v];
  if (reached != g.vertices())
    return false;
  std::array<Mask, 12> local{};
  auto add = [&](int a, int b) {
    local[a] |= 1U << b;
    local[b] |= 1U << a;
  };
  for (int a = 0; a < 3; ++a) {
    for (int b = a + 1; b < 3; ++b)
      add(a, b);
    for (int t = 3; t < 6; ++t)
      add(a, t);
  }
  for (int v = 0; v < g.order; ++v) {
    add(0, v + 6);
    for (int w = v + 1; w < g.order; ++w)
      if (g.neighbors[v] >> w & 1U)
        add(v + 6, w + 6);
    for (int t = 0; t < 3; ++t)
      if (contacts[t] >> v & 1U)
        add(v + 6, t + 3);
  }
  for (int a = 0; a < 6 + g.order; ++a)
    for (int b = a + 1; b < 6 + g.order; ++b) {
      if (!(local[a] >> b & 1U))
        continue;
      Mask common = local[a] & local[b];
      int count = std::popcount(common);
      if (count > 4 || (a == 0 && count < 2))
        return false;
      if (count == 4) {
        int degree_sum = 0;
        for (Mask c = common; c; c &= c - 1)
          degree_sum += std::popcount(local[std::countr_zero(c)] & common);
        if (degree_sum > 6)
          return false;
      }
    }
  return true;
}

struct ContactMatching {
  Mask private_ends{}, leaf_ends{};
  Contacts selected{};
};
// Each leaf uses either one incident contact edge or none.
std::vector<ContactMatching> contact_matchings(const Contacts &contacts) {
  std::vector<ContactMatching> rows(1);
  for (int t = 0; t < 3; ++t) {
    size_t n = rows.size();
    for (size_t i = 0; i < n; ++i)
      for (Mask avail = contacts[t] & ~rows[i].private_ends; avail;
           avail &= avail - 1) {
        auto row = rows[i];
        Mask bit = avail & -avail;
        row.selected[t] = bit;
        row.private_ends |= bit;
        row.leaf_ends |= 1U << t;
        rows.push_back(row);
      }
  }
  return rows;
}

Profile profile(const PrivateGraph &g, const Contacts &contacts,
                const std::vector<ContactMatching> &matchings) {
  Profile best;
  best.fill(100);
  for (Mask q = 0; q <= g.vertices(); ++q) {
    if (g.required[q] < 0)
      continue;
    Mask forced = g.required[q];
    for (const auto &m : matchings) {
      if (forced & m.private_ends)
        continue;
      Mask needed = 0;
      for (int t = 0; t < 3; ++t)
        if (contacts[t] & ~(q | m.selected[t]))
          needed |= 1U << t;
      int size = std::popcount(forced) / 2 + std::popcount(m.leaf_ends) +
                 g.matching[g.vertices() ^ (m.private_ends | forced)];
      int &cell = best[8 * m.leaf_ends + needed];
      cell = std::min(cell, std::popcount(q) - size);
    }
  }
  // Minimize over available leaf spokes for matching, and over supplied spokes
  // for covering.
  for (int bit = 1; bit < 64; bit *= 2)
    for (int i = 0; i < 64; ++i)
      if (i & bit)
        best[i] = std::min(best[i], best[i ^ bit]);
  Profile result;
  for (int i = 0; i < 64; ++i)
    result[i] =
        best[i ^ 56]; // core-spent mask is the complement of available leaves
  return result;
}

bool dominates(const Profile &upper, const Profile &lower) {
  for (int i = 0; i < 64; ++i)
    if (upper[i] < lower[i])
      return false;
  return true;
}

int main() {
  int ns, np, nt, ng;
  if (!(std::cin >> ns >> np >> nt >> ng) || ns <= 0 || np <= 0 || nt <= 0 ||
      ng <= 0)
    return 1;
  std::vector<std::pair<int, int>> singles(ns);
  std::vector<std::array<int, 3>> pairs(np);
  std::vector<std::array<int, 4>> triples(nt);
  for (auto &[i, k] : singles)
    std::cin >> i >> k;
  for (auto &[i, j, k] : pairs)
    std::cin >> i >> j >> k;
  for (auto &[i, j, k, d] : triples)
    std::cin >> i >> j >> k >> d;
  auto singleton = [&](const Profile &p) {
    for (auto [i, k] : singles)
      if (p[i] + k <= 0)
        return true;
    return false;
  };
  std::vector<Profile> frontier;
  int count = 0, ordinary = 0, augmented = 0;
  for (int h = 0; h < ng; ++h) {
    PrivateGraph g{};
    std::cin >> g.order;
    if (g.order < 0 || g.order > 6)
      return 1;
    for (int i = 0; i < g.order; ++i)
      std::cin >> g.neighbors[i];
    g.prepare();
    auto remainders = private_packings(g);
    std::vector<Mask> options;
    for (Mask v = 1; v <= g.vertices(); ++v)
      if (std::popcount(v) <= 2)
        options.push_back(v);
    // The three leaves are labelled. Visit every ordered triple of their
    // contact sets.
    for (Mask a : options)
      for (Mask b : options)
        for (Mask c : options) {
          Contacts contacts = {a, b, c};
          if (!admissible(g, contacts))
            continue;
          ++count;
          auto matchings = contact_matchings(contacts);
          Profile p = profile(g, contacts, matchings);
          if (singleton(p)) {
            ++ordinary;
            continue;
          }
          for (const auto &r : remainders)
            if (r.packed) {
              auto q = profile(r.graph, contacts, matchings);
              for (int i = 0; i < 64; ++i)
                p[i] = std::min(p[i], r.packed + q[i]);
            }
          if (singleton(p)) {
            ++augmented;
            continue;
          }
          if (std::any_of(frontier.begin(), frontier.end(),
                          [&](const auto &f) { return dominates(f, p); }))
            continue;
          std::erase_if(frontier,
                        [&](const auto &f) { return dominates(p, f); });
          frontier.push_back(p);
        }
  }
  if (!std::cin || frontier.empty())
    return 1;
  std::vector<std::set<int>> bad(frontier.size());
  int bad_pairs = 0, residual = 0, misses = 0;
  for (size_t a = 0; a < frontier.size(); ++a)
    for (size_t b = 0; b <= a; ++b) {
      bool pass = false;
      for (auto [i, j, k] : pairs)
        if (frontier[a][i] + frontier[b][j] + k <= 0) {
          pass = true;
          break;
        }
      if (!pass) {
        bad[a].insert(b);
        bad[b].insert(a);
        ++bad_pairs;
      }
    }
  for (int a = 0; a < static_cast<int>(frontier.size()); ++a)
    for (int b : bad[a])
      if (b <= a)
        for (int c : bad[b])
          if (c <= b && bad[a].count(c)) {
            ++residual;
            bool pass = false;
            for (auto [i, j, k, d] : triples)
              if (frontier[a][i] + frontier[b][j] + frontier[c][k] + d <= 0) {
                pass = true;
                break;
              }
            if (!pass)
              ++misses;
          }
  std::cout << "{\"side_patterns\":" << count
            << ",\"ordinary_singletons\":" << ordinary
            << ",\"additional_singletons\":" << augmented
            << ",\"remaining_sides\":" << count - ordinary - augmented
            << ",\"maximal_profiles\":" << frontier.size()
            << ",\"pair_states\":" << np << ",\"triple_states\":" << nt
            << ",\"residual_pairs\":" << bad_pairs
            << ",\"pairwise_uncovered_triples\":" << residual
            << ",\"uncovered_triples\":" << misses << "}\n";
  return misses ? 1 : 0;
}
