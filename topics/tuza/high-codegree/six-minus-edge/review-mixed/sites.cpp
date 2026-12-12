#ifdef NDEBUG
#error The independent certificate checks require assertions.
#endif
// Rooted links of each spike degree, distinguished as three other centers and
// two tips.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using V = unsigned;
using Graph = std::array<V, 11>;
using Edge = std::pair<int, int>;
V bit(int v) { return 1u << v; }
int pop(V v) { return std::popcount(v); }
int first(V v) { return std::countr_zero(v); }
void set_edge(Graph &g, int a, int b) {
  g[a] |= bit(b);
  g[b] |= bit(a);
}
bool edge(const Graph &g, int a, int b) { return g[a] & bit(b); }
int induced(const Graph &g, V S) {
  int total = 0;
  while (S) {
    int v = first(S);
    S &= S - 1;
    total += pop(S & g[v]);
  }
  return total;
}
bool admissible(const Graph &g) {
  for (int i = 0; i < 11; i++) {
    int d = pop(g[i]);
    if (d == 1 || d > 5 || induced(g, g[i]) > 5)
      return false;
    for (int j = 0; j < i; j++)
      if (edge(g, i, j)) {
        V D = g[i] & g[j];
        if (pop(D) > 3 || pop(D) + induced(g, D) > 5)
          return false;
      }
  }
  return true;
}
struct Witness {
  V bought = 0;
  std::vector<Edge> matched;
  std::vector<std::array<int, 3>> rims;
};
struct Star {
  const Graph &g;
  std::array<int, 2048> memo;
  Star(const Graph &g) : g(g) {
    memo.fill(-1);
    memo[0] = 0;
  }
  int mat(V S) {
    if (memo[S] >= 0)
      return memo[S];
    int v = first(S);
    V rest = S ^ bit(v);
    int best = mat(rest);
    for (V ns = rest & g[v]; ns; ns &= ns - 1)
      best = std::max(best, 1 + mat(rest ^ bit(first(ns))));
    return memo[S] = best;
  }
  bool reduced(int rims, bool selective, Witness &wit) {
    V live = 0;
    for (int i = 0; i < 11; i++)
      if (g[i])
        live |= bit(i);
    const int ceiling = pop(live) / 2;
    // Iterate actual purchased vertices only; isolated vertices cannot match.
    for (V Q = live;; Q = (Q - 1) & live) {
      int need = std::max(1, pop(Q) + rims);
      if (need <= ceiling) {
        V free = Q, remaining = live ^ Q;
        int forced = 0;
        bool ok = true;
        for (V s = remaining; s; s &= s - 1) {
          int v = first(s);
          V N = g[v] & remaining;
          if (!N) {
            free |= bit(v);
            continue;
          }
          if (pop(N) == 1 && (g[first(N)] & remaining) == bit(v)) {
            if (first(N) > v)
              forced++;
          } else if (!selective) {
            ok = false;
            break;
          }
        }
        if (ok && forced + mat(free) >= need) {
          wit.bought = Q;
          for (V r = remaining; r; r &= r - 1) {
            int i = first(r);
            V n = g[i] & remaining;
            if (pop(n) == 1 && first(n) > i &&
                (g[first(n)] & remaining) == bit(i))
              wit.matched.emplace_back(i, first(n));
          }
          while (free) {
            int i = first(free);
            int k = mat(free);
            free ^= bit(i);
            if (mat(free) == k)
              continue;
            V ns = g[i] & free;
            while (ns && 1 + mat(free ^ bit(first(ns))) != k)
              ns &= ns - 1;
            assert(ns);
            int j = first(ns);
            free ^= bit(j);
            wit.matched.emplace_back(i, j);
          }
          return true;
        }
      }
      if (!Q)
        break;
    }
    return false;
  }
};
using Tri = std::array<int, 3>;
bool single(const Graph &g, const std::vector<Tri> &ts, int first_triangle,
            int paid, bool selective, Witness &wit) {
  Star star(g);
  if (star.reduced(paid, selective, wit))
    return true;
  for (int j = first_triangle; j < int(ts.size()); j++) {
    auto [a, b, c] = ts[j];
    if (!edge(g, a, b) || !edge(g, a, c) || !edge(g, b, c))
      continue;
    auto r = g;
    r[a] ^= bit(b) | bit(c);
    r[b] ^= bit(a) | bit(c);
    r[c] ^= bit(a) | bit(b);
    if (single(r, ts, j + 1, paid + 1, selective, wit)) {
      wit.rims.push_back(ts[j]);
      return true;
    }
  }
  return false;
}
void verify(const Graph &g, const Witness &w) {
  std::array<V, 12> actual{}, occ{}, buy{};
  for (int i = 0; i < 11; i++)
    for (int j = 0; j < 11; j++)
      if (edge(g, i, j))
        actual[i] |= bit(j);
  for (int i = 0; i < 11; i++)
    if (g[i]) {
      actual[i] |= bit(11);
      actual[11] |= bit(i);
    }
  auto select = [&](int i, int j) {
    assert(actual[i] & bit(j));
    buy[i] |= bit(j);
    buy[j] |= bit(i);
  };
  auto mark = [&](int i, int j) {
    assert(actual[i] & bit(j));
    assert(!(occ[i] & bit(j)));
    occ[i] |= bit(j);
    occ[j] |= bit(i);
  };
  for (V s = w.bought; s; s &= s - 1)
    select(11, first(s));
  for (auto [u, v] : w.matched) {
    select(u, v);
    mark(u, v);
    mark(11, u);
    mark(11, v);
  }
  for (auto [u, v, t] : w.rims) {
    select(u, v);
    select(v, t);
    select(t, u);
    mark(u, v);
    mark(v, t);
    mark(t, u);
  }
  int cost = 0;
  for (auto ns : buy)
    cost += pop(ns);
  assert(w.matched.size() + w.rims.size() > 0 &&
         cost <= 4 * (w.matched.size() + w.rims.size()));
  for (int i = 0; i < 12; i++)
    for (int j = i + 1; j < 12; j++)
      if ((occ[i] & ~buy[i]) & bit(j)) {
        assert(j == 11);
        for (V s = actual[i] & actual[j]; s; s &= s - 1)
          assert((buy[i] | buy[j]) & bit(first(s)));
      }
}
struct Totals {
  long all = 0, admitted = 0, standard = 0, additional = 0, remain = 0,
       orbits = 0;
};
int main(int argc, char **argv) {
  assert(argc == 3 || argc == 4);
  int spikes = std::stoi(argv[2]);
  assert(0 <= spikes && spikes <= 3);
  bool orbits = argc == 4 && std::string(argv[3]) == "orbits";
  bool strong = std::string(argv[1]) == "strong";
  assert(strong || std::string(argv[1]) == "basic");
  Totals grand;
  long former_normalized_survivors = 0;
  std::array<std::array<int, 6>, 6> label{};
  std::vector<Edge> pairs;
  for (int i = 0; i < 6; i++)
    for (int j = i + 1; j < 6; j++) {
      label[i][j] = label[j][i] = pairs.size();
      pairs.push_back({i, j});
    }
  for (int z = 0; z <= 2; z++)
    for (int a = 0; a + z <= 2; a++)
      for (int b = a; b + z <= 2; b++) {
        if (a + b + z + spikes > 6)
          continue;
        // Distinct spike color; its adjacent center permutes along with it.
        std::vector<int> col(spikes, 4);
        col.insert(col.end(), a, 1);
        col.insert(col.end(), b, 2);
        col.insert(col.end(), z, 3);
        col.resize(6, 0);
        std::vector<std::array<std::array<V, 128>, 3>> gens;
        for (int s = 1; s < 6; s++)
          if (col[s] == col[s - 1]) {
            std::array<int, 6> p{0, 1, 2, 3, 4, 5};
            std::swap(p[s], p[s - 1]);
            std::array<std::array<V, 128>, 3> lut{};
            for (int i = 0; i < 15; i++) {
              auto [u, v] = pairs[i];
              for (int j = 0; j < 128; j++)
                if (j & bit(i % 7))
                  lut[i / 7][j] |= bit(label[p[u]][p[v]]);
            }
            gens.push_back(lut);
          }
        std::vector<bool> seen(1 << 15);
        for (int m = 0; m < (1 << 15); m++)
          if (!seen[m]) {
            std::vector<V> orb{(V)m};
            seen[m] = true;
            for (size_t j = 0; j < orb.size(); j++)
              for (auto &g : gens) {
                V v = orb[j],
                  w = g[0][v & 127] | g[1][(v >> 7) & 127] | g[2][v >> 14];
                if (!seen[w]) {
                  orb.push_back(w);
                  seen[w] = true;
                }
              }
            long weight = orb.size();
            grand.all += weight;
            Graph g{};
            for (int u = 0; u < 3; u++)
              for (int v = u + 1; v < 5; v++)
                set_edge(g, u, v);
            for (int i = 0; i < spikes; i++)
              set_edge(g, i, 5 + i);
            for (int i = 0; i < 6; i++)
              for (int j = 0; j < 2; j++)
                if (col[i] & bit(j))
                  set_edge(g, 5 + i, 3 + j);
            for (int i = 0; i < 15; i++)
              if (m & bit(i)) {
                auto [u, v] = pairs[i];
                set_edge(g, u + 5, v + 5);
              }
            if (!admissible(g))
              continue;
            grand.admitted += weight;
            std::vector<Tri> ts;
            for (int u = 0; u < 11; u++)
              for (int v = 0; v < u; v++)
                for (int w = 0; w < v; w++)
                  if (edge(g, u, v) && edge(g, u, w) && edge(g, v, w))
                    ts.push_back({u, v, w});
            Witness w;
            if (single(g, ts, 0, 0, false, w)) {
              verify(g, w);
              grand.standard += weight;
              continue;
            }
            if (a <= b)
              former_normalized_survivors += weight;
            if (strong && single(g, ts, 0, 0, true, w)) {
              verify(g, w);
              grand.additional += weight;
              continue;
            }
            grand.remain += weight;
            grand.orbits++;
            if (orbits)
              orb.resize(1);
            for (V mask : orb)
              std::cout << spikes << ' ' << a << ' ' << b << ' ' << z << ' '
                        << mask << '\n';
          }
      }
  std::cerr << "Full-star survivors with a<=b: " << former_normalized_survivors
            << "\n";
  std::cerr << "oriented words " << grand.all << " admissible "
            << grand.admitted << " full-star " << grand.standard
            << " additional selective " << grand.additional << " remaining "
            << grand.remain << " / " << grand.orbits << " orbits\n";
}
