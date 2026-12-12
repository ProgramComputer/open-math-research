#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <string>

#include <unordered_map>
#include <vector>
using M = unsigned;
M bit(int v) { return 1u << v; }
using E = std::pair<int, int>;
struct Link {
  std::array<M, 11> n{};
  std::vector<E> es;
  std::array<M, 11> star{};
  void add(int a, int b) {
    n[a] |= bit(b);
    n[b] |= bit(a);
    // Invalid pre-filter graphs can have over 32 edges. Every admissible
    // graph has maximum degree five on eleven vertices, hence at most 27.
    if (es.size() < 32) {
      star[a] |= bit(es.size());
      star[b] |= bit(es.size());
    }
    es.emplace_back(a, b);
  }
  int inside(M s) const {
    int k = 0;
    while (s) {
      int v = std::countr_zero(s);
      s ^= bit(v);
      k += std::popcount(s & n[v]);
    }
    return k;
  }
  bool valid(bool twins) const {
    for (M row : n)
      if (std::popcount(row) < 2 || std::popcount(row) > 5 || inside(row) > 5)
        return false;
    for (auto [a, b] : es) {
      M common = n[a] & n[b];
      if (twins) {
        if (2 + std::popcount(common) > 5 ||
            2 * std::popcount(common) + inside(common) > 5)
          return false;
      } else if (1 + std::popcount(common) > 5 ||
                 std::popcount(common) + inside(common) > 5 ||
                 (std::popcount(common) == 4 && inside(common)))
        return false;
    }
    return true;
  }
};
struct Matching {
  M es, incident;
};
struct Test {
  const Link &g;
  std::vector<Matching> matches;
  std::unordered_map<M, int> vc;
  std::array<int, 2048> pairmemo;
  Test(const Link &g) : g(g) { pairmemo.fill(-1); }
  int matching(M v) {
    auto &s = pairmemo[v];
    if (s >= 0)
      return s;
    if (!v)
      return s = 0;
    int a = std::countr_zero(v);
    M rest = v ^ bit(a);
    int best = matching(rest);
    for (M nb = g.n[a] & rest; nb; nb &= nb - 1)
      best = std::max(best, 1 + matching(rest ^ (nb & -nb)));
    return s = best;
  }
  bool single() {
    const int max = matching(2047);
    for (M buy = 0; buy < 2048; buy++) {
      int target = std::max(1, std::popcount(buy));
      if (target > max)
        continue;
      M rest = 2047 ^ buy, avail = buy;
      int isolated_edges = 0;
      for (M s = rest; s; s &= s - 1) {
        int v = std::countr_zero(s);
        M neighbors = g.n[v] & rest;
        if (!neighbors) {
          avail |= bit(v);
          continue;
        }
        if (!std::has_single_bit(neighbors) || neighbors < bit(v))
          continue;
        if ((g.n[std::countr_zero(neighbors)] & rest) == bit(v))
          isolated_edges++;
      }
      if (isolated_edges + matching(avail) >= target)
        return true;
    }
    return false;
  }
  void enumerate(M free, M picked, M adjacent) {
    if (!free) {
      if (picked)
        matches.push_back({picked, adjacent});
      return;
    }
    int a = std::countr_zero(free);
    free ^= bit(a);
    enumerate(free, picked, adjacent);
    for (M s = g.n[a] & free; s; s &= s - 1) {
      int b = std::countr_zero(s);
      M e = g.star[a] & g.star[b];
      enumerate(free ^ bit(b), picked | e, adjacent | g.star[a] | g.star[b]);
    }
  }
  int cover(M es) {
    if (!es)
      return 0;
    auto it = vc.find(es);
    if (it != vc.end())
      return it->second;
    auto [a, b] = g.es[std::countr_zero(es)];
    return vc[es] =
               1 + std::min(cover(es & ~g.star[a]), cover(es & ~g.star[b]));
  }
  int dual() {
    enumerate(2047, 0, 0);
    std::stable_sort(matches.begin(), matches.end(),
                     [](const auto &a, const auto &b) {
                       return std::popcount(a.es) > std::popcount(b.es);
                     });
    // All matched rim edges paid once; buy spokes to cover each remaining
    // affected rim separately at its own apex.
    for (int i = 0; i < (int)matches.size(); i++)
      for (int j = i + 1; j < (int)matches.size(); j++) {
        const auto &a = matches[i], &b = matches[j];
        if (a.es & b.es)
          continue;
        M U = a.es | b.es;
        int total = std::popcount(U), first = cover(a.incident & ~U);
        if (first + cover(b.incident & ~U) <= total)
          return 1;
      }
    return 0;
  }
};
struct Census {
  std::vector<E> opt;
  std::vector<std::array<int, 21>> sym;
  std::array<long, 6> lab{}, orbits{};
  std::array<int, 3> types;
  bool fixed(int a, int b) const {
    if (a > b)
      std::swap(a, b);
    if (a < 3 || group(a) != group(b))
      return false;
    int t = group(a), offset = 3 + 3 * t;
    int index = (a == offset) ? b - a - 1 : 2;
    return index < types[t];
  }
  Census(int a0, int b0, int c0) : types{a0, b0, c0} {
    for (int i = 3; i < 11; i++)
      for (int j = i + 1; j < 11; j++)
        if (group(i) != group(j))
          opt.emplace_back(i, j);
    std::array<int, 3> a{3, 4, 5};
    do {
      std::array<int, 3> b{6, 7, 8};
      do {
        for (int flip = 0; flip < 2; flip++)
          for (int swap = 0; swap < 2; swap++) {
            std::array<int, 11> p{0,    1,    2,    a[0],     a[1],     a[2],
                                  b[0], b[1], b[2], 9 + flip, 10 - flip};
            if (swap) {
              std::swap(p[0], p[1]);
              for (int v = 3; v < 9; v++)
                p[v] += (p[v] < 6 ? 3 : -3);
            }
            bool keep = true;
            for (int i = 3; i < 11; i++)
              for (int j = i + 1; j < 11; j++)
                if (fixed(i, j) != fixed(p[i], p[j]))
                  keep = false;
            if (!keep)
              continue;
            std::array<int, 21> q;
            for (int i = 0; i < 21; i++) {
              auto [u, v] = opt[i];
              int x = p[u], y = p[v];
              if (x > y)
                std::swap(x, y);
              q[i] = std::find(opt.begin(), opt.end(), E{x, y}) - opt.begin();
            }
            sym.push_back(q);
          }
      } while (std::next_permutation(b.begin(), b.end()));
    } while (std::next_permutation(a.begin(), a.end()));
  }
  int group(int i) const { return i < 6 ? 0 : i < 9 ? 1 : 2; }
  void run() {
    std::vector<bool> visited(bit(21));

    for (M code = 0; code < bit(21); code++) {
      if (visited[code])
        continue;
      int orbit = 0;
      for (auto &q : sym) {
        M j = 0;
        for (M s = code; s; s &= s - 1)
          j |= bit(q[std::countr_zero(s)]);
        if (!visited[j]) {
          visited[j] = true;
          orbit++;
        }
      }
      auto count = [&](int k) {
        lab[k] += orbit;
        orbits[k]++;
      };
      count(0);
      Link g;
      g.add(0, 1);
      g.add(0, 2);
      g.add(1, 2);
      for (int i = 3; i < 11; i++)
        g.add(group(i), i);
      for (int i = 3; i < 11; i++)
        for (int j = i + 1; j < 11; j++)
          if (fixed(i, j))
            g.add(i, j);
      for (int j = 0; j < 21; j++)
        if (code & bit(j))
          g.add(opt[j].first, opt[j].second);
      // Count the earlier single-apex overdomain only for comparison.
      if (g.valid(false))
        count(1);
      if (!g.valid(true))
        continue;
      count(2);
      Test t(g);
      if (t.single()) {
        count(3);
        continue;
      }
      if (t.dual()) {
        count(4);
        continue;
      }
      count(5);
      std::cout << code << ' ' << orbit << '\n';
    }
    std::cerr << types[0] << ' ' << types[1] << ' ' << types[2];
    for (int i = 0; i < 6; i++)
      std::cerr << ' ' << orbits[i] << '/' << lab[i];
    std::cerr << "\n";
  }
};
int main(int argc, char **argv) {
  if (argc != 4)
    return 2;
  const int a = std::stoi(argv[1]), b = std::stoi(argv[2]),
            c = std::stoi(argv[3]);
  if (a < 0 || a > b || b > 3 || c < 0 || c > 1)
    return 2;
  Census(a, b, c).run();
}
