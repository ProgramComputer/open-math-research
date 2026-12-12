// Reconstruct ordered K5 links and test all locally insured packings.
#ifdef NDEBUG
#error This program requires assertions.
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using Mask = uint64_t;
using S = unsigned;
using G = std::array<S, 11>;
Mask bit(int i) { return Mask(1) << i; }
int n(S x) { return std::popcount(x); }
int lo(Mask x) { return std::countr_zero(x); }
void join(G &g, int a, int b) {
  g[a] |= bit(b);
  g[b] |= bit(a);
}
int edges(const G &g, S set) {
  int r = 0;
  for (S p = set; p; p &= p - 1)
    r += n(set & g[lo(p)]);
  return r / 2;
}
bool possible(const G &g) {
  S clique_vertices = 0;
  for (int i = 0; i < 11; i++) {
    int d = n(g[i]);
    if (d == 1 || d > 5 || edges(g, g[i]) > 5)
      return false;
    for (int j = 0; j < i; j++)
      if (g[i] & bit(j)) {
        S both = g[i] & g[j];
        if (n(both) > 3 || edges(g, both) + n(both) > 5)
          return false;
        for (int k = 0; k < j; k++)
          if (both & bit(k)) {
            S fourth = both & g[k] & (bit(k) - 1);
            for (; fourth; fourth &= fourth - 1) {
              S clique = bit(i) | bit(j) | bit(k) | bit(lo(fourth));
              if (clique & clique_vertices)
                return false;
              clique_vertices |= clique;
            }
          }
      }
  }
  return true;
}
struct Solver {
  G g;
  int count = 0, degroot = 0;
  std::array<std::array<Mask, 11>, 11> e{};
  std::array<Mask, 11> star{};
  std::array<Mask, 2048> incident{};
  std::vector<Mask> rims;
  std::vector<std::pair<S, Mask>> arcs;
  std::array<std::pair<int, int>, 55> ends{};
  std::map<Mask, int> vc;
  Solver(G gr) : g(gr) {
    for (int i = 0; i < 11; i++) {
      if (g[i])
        ++degroot;
      for (int j = 0; j < i; j++)
        if (g[i] & bit(j)) {
          ends[count] = {i, j};
          Mask m = bit(count++);
          e[i][j] = e[j][i] = m;
          star[i] |= m;
          star[j] |= m;
          arcs.push_back({S(bit(i) | bit(j)), m});
        }
    }
    for (int i = 1; i < 2048; i++)
      incident[i] = incident[i & (i - 1)] | star[lo(i)];
    for (int i = 0; i < 11; i++)
      for (int j = 0; j < i; j++)
        for (int k = 0; k < j; k++)
          if (e[i][j] && e[i][k] && e[j][k])
            rims.push_back(e[i][j] | e[i][k] | e[j][k]);
    vc[0] = 0;
  }
  int cover(Mask m) {
    if (auto v = vc.find(m); v != vc.end())
      return v->second;
    auto [a, b] = ends[lo(m)];
    return vc[m] = 1 + std::min(cover(m & ~star[a]), cover(m & ~star[b]));
  }
  bool match(int k, S used, Mask packed, int charge, bool positive) {
    // Number of rims paid minus twice all packed triangles equals charge.
    if (positive && charge <= 0 && cover(incident[used] & ~packed) <= -charge)
      return true;
    for (int j = k; j < (int)arcs.size(); j++) {
      auto [s, m] = arcs[j];
      if ((s & used) || (m & packed))
        continue;
      if (match(j + 1, used | s, packed | m, charge - 1, true))
        return true;
    }
    return false;
  }
  bool triangles(int i, Mask packed, int count) {
    if (match(0, 0, packed, count, count != 0))
      return true;
    if (count >= degroot / 2)
      return false;
    for (int j = i; j < (int)rims.size(); j++)
      if (!(packed & rims[j]) && triangles(j + 1, packed | rims[j], count + 1))
        return true;
    return false;
  }
};
int main(int argc, char **argv) {
  assert(argc == 2);
  int s = std::stoi(argv[1]);
  assert(s == 3 || s == 4);
  std::array<std::pair<int, int>, 21> pair;
  int lab[7][7]{};
  for (int a = 0, k = 0; a < 7; a++)
    for (int b = 0; b < a; b++, k++) {
      pair[k] = {a, b};
      lab[a][b] = lab[b][a] = k;
    }
  std::vector<std::array<std::array<S, 128>, 3>> transform;
  std::array<int, 7> p{0, 1, 2, 3, 4, 5, 6};
  do {
    do {
      std::array<std::array<S, 128>, 3> mm{};
      for (int k = 0; k < 21; k++) {
        auto [a, b] = pair[k];
        for (int j = 0; j < 128; j++)
          if (j & bit(k % 7))
            mm[k / 7][j] |= bit(lab[p[a]][p[b]]);
      }
      transform.push_back(mm);
    } while (std::next_permutation(p.begin() + s, p.end()));
  } while (std::next_permutation(p.begin(), p.begin() + s));
  assert(transform.size() == 144);
  std::vector<bool> seen(1 << 21);
  int total = 0, valid = 0, single = 0, remaining = 0, weight = 0;
  for (unsigned m = 0; m < (1u << 21); m++) {
    if (seen[m])
      continue;
    total++;
    int size = 0;
    for (auto &map : transform) {
      S q = map[0][m & 127] | map[1][(m >> 7) & 127] | map[2][m >> 14];
      if (!seen[q])
        size++;
      seen[q] = true;
    }
    weight += size;
    G graph{};
    for (int i = 0; i < 4; i++) {
      for (int j = 0; j < i; j++)
        join(graph, i, j);
      if (i < s)
        join(graph, i, 4 + i);
    }
    for (int j = 0; j < 21; j++)
      if (m & bit(j)) {
        auto [a, b] = pair[j];
        join(graph, a + 4, b + 4);
      }
    if (!possible(graph))
      continue;
    valid++;
    Solver solve(graph);
    if (solve.triangles(0, 0, 0)) {
      single++;
      continue;
    }
    remaining++;
    std::cout << m << ' ' << size << '\n';
  }
  assert(weight == (1 << 21));
  std::cerr << "Total tables " << weight << ", orbits " << total
            << ", admissible " << valid << ", reduced " << single
            << ", retained " << remaining << "\n";
}
