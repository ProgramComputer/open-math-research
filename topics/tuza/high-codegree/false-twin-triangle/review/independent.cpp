// Standalone check of the categorical census and certificates. C++20.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
using Bits = unsigned;
using Edge = std::pair<int, int>;
using Graph = std::array<Bits, 13>;
using Type = std::array<int, 3>;
constexpr int size = 1 << 21;
int group(int v) { return v < 6 ? 0 : v < 9 ? 1 : 2; }
Bits b(int i) { return 1u << i; }
int first(Bits a) { return std::countr_zero(a); }
int pop(Bits a) { return std::popcount(a); }
void check(bool test) {
  if (!test)
    std::abort();
}
void add(Graph &g, int u, int v) {
  g[u] |= b(v);
  g[v] |= b(u);
}
bool has(const Graph &g, int u, int v) { return g[u] & b(v); }
bool admissible(const Graph &g) {
  for (int u = 0; u < 13; u++)
    for (Bits nbr = g[u] & ~(b(u + 1) - 1); nbr; nbr &= nbr - 1) {
      int v = first(nbr);
      Bits common = g[u] & g[v];
      if (pop(common) < 2 || pop(common) > 5)
        return false;
      int cliques = 0;
      while (common) {
        int k = first(common);
        common &= common - 1;
        cliques += pop(common & g[k]);
      }
      if (cliques > 5)
        return false;
    }
  return true;
}
struct Sym {
  std::array<std::array<Bits, 128>, 3> lut{};
  Sym(const std::vector<Edge> &optional, std::array<int, 11> p) {
    for (int i = 0; i < 21; i++) {
      auto [u, v] = optional[i];
      int x = p[u], y = p[v];
      auto dest = std::find(optional.begin(), optional.end(),
                            Edge(std::min(x, y), std::max(x, y)));
      check(dest != optional.end());
      for (int j = 0; j < 128; j++)
        if (j & b(i % 7))
          lut[i / 7][j] |= b(dest - optional.begin());
    }
  }
  Bits operator()(Bits s) const {
    return lut[0][s & 127] | lut[1][(s >> 7) & 127] | lut[2][(s >> 14) & 127];
  }
};
struct Matching {
  Bits rims, vertices, affected;
};
struct Certificates {
  const Graph &g;
  std::vector<Edge> rim;
  std::array<Bits, 11> touches{};
  std::vector<Matching> match;
  std::unordered_map<Bits, Bits>
      cache; // remaining rim set -> actual spoke endpoints
  Certificates(const Graph &g) : g(g) {
    match.push_back({0, 0, 0});
    // Build every matching by appending successive rim edges.
    for (int i = 0; i < 11; i++)
      for (int j = i + 1; j < 11; j++)
        if (has(g, i, j)) {
          Bits ends = b(i) | b(j), edge = b(rim.size());
          size_t prior = match.size();
          for (size_t k = 0; k < prior; k++)
            if (!(ends & match[k].vertices))
              match.push_back(
                  {match[k].rims | edge, match[k].vertices | ends, 0});
          rim.emplace_back(i, j);
          touches[i] |= edge;
          touches[j] |= edge;
        }
    match.erase(match.begin());
    for (auto &m : match)
      for (Bits s = m.vertices; s; s &= s - 1)
        m.affected |= touches[first(s)];
    std::sort(match.begin(), match.end(),
              [](auto m, auto n) { return pop(m.rims) > pop(n.rims); });
  }
  Bits cover(Bits edges) {
    if (!edges)
      return 0;
    auto found = cache.find(edges);
    if (found != cache.end())
      return found->second;
    // Branch between buying u and buying *all* its neighbors.
    auto [u, v] = rim[first(edges)];
    Bits neighbors = 0, rest = edges;
    for (Bits star = edges & touches[u]; star; star &= star - 1) {
      auto [a, c] = rim[first(star)];
      int w = (u == a ? c : a);
      neighbors |= b(w);
      rest &= ~touches[w];
    }
    Bits buy_u = b(u) | cover(edges & ~touches[u]);
    Bits buy_neighbors = neighbors | cover(rest);
    Bits best = pop(buy_u) < pop(buy_neighbors) ? buy_u : buy_neighbors;
    cache.emplace(edges, best);
    return best;
  }
  void verify(Matching m, Matching n, Bits buyx, Bits buyy) const {
    Graph packed{}, paid{};
    int count = 0;
    auto cone = [&](Bits edges, int apex) {
      for (; edges; edges &= edges - 1) {
        auto [u, v] = rim[first(edges)];
        check(has(g, u, v) && has(g, u, apex) && has(g, v, apex));
        check(!has(packed, u, v) && !has(packed, u, apex) &&
              !has(packed, v, apex));
        add(packed, u, v);
        add(packed, u, apex);
        add(packed, v, apex);
        add(paid, u, v);
        count++;
      }
    };
    cone(m.rims, 11);
    cone(n.rims, 12);
    for (Bits s = buyx; s; s &= s - 1)
      add(paid, 11, first(s));
    for (Bits s = buyy; s; s &= s - 1)
      add(paid, 12, first(s));
    int paid_twice = 0;
    for (int i = 0; i < 13; i++) {
      check(!(paid[i] & ~g[i]));
      paid_twice += pop(paid[i]);
    }
    check(count > 0 && paid_twice <= 4 * count);
    for (int i = 0; i < 13; i++)
      for (int j = i + 1; j < 13; j++)
        if (has(packed, i, j) && !has(paid, i, j)) {
          check(j >= 11);
          for (Bits k = g[i] & g[j]; k; k &= k - 1)
            check(has(paid, i, first(k)) || has(paid, j, first(k)));
        }
  }
  int run() {
    for (auto m : match) {
      Bits c = cover(m.affected & ~m.rims);
      if (pop(c) <= pop(m.rims)) {
        verify(m, {}, c, 0);
        return 1;
      }
    }
    for (size_t i = 0; i < match.size(); i++)
      for (size_t j = i + 1; j < match.size(); j++) {
        auto m = match[i], n = match[j];
        if (m.rims & n.rims)
          continue;
        Bits all = m.rims | n.rims;
        Bits x = cover(m.affected & ~all), y = cover(n.affected & ~all);
        if (pop(x) + pop(y) <= pop(all)) {
          verify(m, n, x, y);
          return 2;
        }
      }
    return 3;
  }
};
void run(Type t, int focus = -1) {
  Graph fixed{};
  for (int i = 0; i < 11; i++) {
    add(fixed, i, 11);
    add(fixed, i, 12);
  }
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < i; j++)
      add(fixed, i, j);
  for (int i = 3; i < 11; i++)
    add(fixed, i, group(i));
  std::vector<Edge> cross;
  Type remaining = t;
  for (int i = 3; i < 11; i++)
    for (int j = i + 1; j < 11; j++) {
      if (group(i) != group(j))
        cross.emplace_back(i, j);
      else if (remaining[group(i)] > 0) {
        add(fixed, i, j);
        remaining[group(i)]--;
      }
    }
  // Each size-three group of type 0 or 3 admits S3, type 1 swaps
  // edge endpoints, type 2 swaps the two leaves. Always swap the size-two
  // group.
  std::array<int, 11> id;
  std::iota(id.begin(), id.end(), 0);
  std::vector<Sym> generators;
  auto swap_pair = [&](int a, int c) {
    auto p = id;
    std::swap(p[a], p[c]);
    generators.emplace_back(cross, p);
  };
  for (int k = 0; k < 2; k++) {
    int start = 3 + 3 * k;
    if (t[k] != 2)
      swap_pair(start, start + 1);
    if (t[k] != 1)
      swap_pair(start + 1, start + 2);
  }
  swap_pair(9, 10);
  if (t[0] == t[1]) {
    auto p = id;
    std::swap(p[0], p[1]);
    for (int i = 3; i < 6; i++)
      std::swap(p[i], p[i + 3]);
    generators.emplace_back(cross, p);
  }
  std::vector<char> seen(size);
  std::vector<int> orbit;
  long orbit_counts[4]{}, weight[4]{};
  for (int seed = (focus < 0 ? 0 : focus);
       seed < (focus < 0 ? size : focus + 1); seed++)
    if (!seen[seed]) {
      orbit.clear();
      orbit.push_back(seed);
      seen[seed] = 1;
      for (size_t q = 0; q < orbit.size(); q++)
        for (const auto &sym : generators) {
          int s = sym(orbit[q]);
          if (!seen[s]) {
            seen[s] = 1;
            orbit.push_back(s);
          }
        }
      Graph g = fixed;
      for (Bits s = seed; s; s &= s - 1) {
        auto [u, v] = cross[first(s)];
        add(g, u, v);
      }
      int category = 0;
      if (admissible(g))
        category = Certificates(g).run();
      orbit_counts[category]++;
      weight[category] += orbit.size();
      if (category == 3)
        std::cerr << t[0] << t[1] << t[2] << ' ' << seed << ' ' << orbit.size()
                  << '\n';
    }
  if (focus < 0)
    check(std::accumulate(weight, weight + 4, 0L) == size);
  std::cout << t[0] << t[1] << t[2];
  for (int i = 0; i < 4; i++)
    std::cout << ' ' << orbit_counts[i] << '/' << weight[i];
  std::cout << std::endl;
}
int main(int argc, char **argv) {
  if (argc == 4 || argc == 5)
    run({std::atoi(argv[1]), std::atoi(argv[2]), std::atoi(argv[3])},
        argc == 5 ? std::atoi(argv[4]) : -1);
  else
    for (int i = 0; i < 4; i++)
      for (int j = i; j < 4; j++)
        for (int k = 0; k < 2; k++)
          run({i, j, k});
}
