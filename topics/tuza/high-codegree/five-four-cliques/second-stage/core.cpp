// For each ordered endpoint configuration, minimize the deficit at every
// boundary of the third star. Only the packed noncentral rims are purchased.
#include "wing.hpp"
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <tuple>
#include <vector>
using M = std::uint64_t;
const int anchor[3][6] = {
    {3, 4, 5, 6, 7, 8}, {3, 4, 5, 6, 9, 10}, {3, 4, 7, 8, 9, 10}};
using Table = std::array<signed char, 4096>;
struct Pattern {
  M occupied = 0, rims = 0;
  std::array<U, 3> b{};
  int n = 0;
};
struct Core {
  M edge[11][11]{}, rimset = 0;
  std::vector<M> triangles;
  std::vector<Pattern> packs;
  std::vector<std::array<M, 64>> req;
  U uncovered[3][3][64]{};
  using Small = std::array<signed char, 64>;
  using Map = std::map<std::pair<M, U>, Small>;
  Core(M m) {
    int k = 0;
    for (int i = 0, h = 0; i < 11; i++)
      for (int j = i + 1; j < 11; j++, h++)
        if (m >> h & 1) {
          edge[i][j] = edge[j][i] = M(1) << k++;
          if (i >= 3)
            rimset |= edge[i][j];
        }
    for (int c = 0; c < 3; c++)
      for (int a = c + 1; a < 11; a++)
        for (int b = a + 1; b < 11; b++)
          if (edge[c][a] && edge[c][b] && edge[a][b])
            triangles.push_back(edge[c][a] | edge[c][b] | edge[a][b]);
    packs.push_back({});
    for (auto t : triangles) {
      size_t n = packs.size();
      for (size_t i = 0; i < n; i++)
        if (!(packs[i].occupied & t)) {
          auto q = packs[i];
          q.occupied |= t;
          q.n++;
          packs.push_back(q);
        }
    }
    for (auto &p : packs) {
      p.rims = p.occupied & rimset;
      for (int c = 0; c < 3; c++)
        for (int j = 0; j < 6; j++)
          if (p.occupied & edge[c][anchor[c][j]])
            p.b[c] |= 1u << j;
    }
    std::sort(packs.begin(), packs.end(), [](const auto &a, const auto &b) {
      return 2 * a.n - std::popcount(a.rims) > 2 * b.n - std::popcount(b.rims);
    });
    req.resize(3);
    for (int c = 0; c < 3; c++)
      for (U f = 0; f < 64; f++)
        for (int j = 0; j < 6; j++)
          for (int k = j + 1; k < 6; k++)
            if (!(f >> j & 1) && !(f >> k & 1))
              req[c][f] |= edge[anchor[c][j]][anchor[c][k]];
    // Missing center edge cd forces the other spoke at each unselected shared
    // anchor.
    for (int c = 0; c < 3; c++)
      for (int d = 0; d < 3; d++)
        for (U f = 0; f < 64; f++)
          for (int j = 0; j < 6; j++)
            for (int k = 0; k < 6; k++)
              if (anchor[c][j] == anchor[d][k] && !(f >> j & 1))
                uncovered[c][d][f] |= 1u << k;
  }
  const Small &spoke_costs(Map &cache, const Table &t, int c, U b, M rim) {
    auto key = std::make_pair(req[c][0] & ~rim, b);
    auto [it, fresh] = cache.try_emplace(key);
    auto &out = it->second;
    if (fresh) {
      for (U f = 0; f < 64; f++)
        out[f] = (req[c][f] & ~rim) ? 80 : std::popcount(f) + t[64 * b + f];
      for (U k = 1; k < 64; k *= 2)
        for (U f = 0; f < 64; f++)
          if (!(f & k))
            out[f] = std::min(out[f], out[f | k]);
    }
    return out;
  }
  Table menu(const Table &A, const Table &B) {
    Table out;
    out.fill(60);
    Map cx, cy;
    for (const auto &p : packs) {
      const auto &hx = spoke_costs(cx, A, 0, p.b[0], p.rims),
                 &hy = spoke_costs(cy, B, 1, p.b[1], p.rims);
      auto *dz = out.data() + 64 * p.b[2];
      int base = std::popcount(p.rims) - 2 * p.n;
      for (U f = 0; f < 64; f++) {
        if (req[2][f] & ~p.rims)
          continue;
        int initial = base + std::popcount(f);
        if (initial + 1 + hx[0] + hy[0] >= dz[f])
          continue;
        U needx = uncovered[2][0][f], needy = uncovered[2][1][f];
        // Purchase xy. The two other center edges are independent decisions.
        int best = 1 + std::min<int>(1 + hx[0], hx[needx]) +
                   std::min<int>(1 + hy[0], hy[needy]);
        // Omit xy. Split its four shared anchors between x and y. At least
        // one of xz and yz must cover the central triangle.
        for (U s = 0; s < 16; s++) {
          U y = 15 ^ s;
          best = std::min<int>(
              best, 1 + hx[s] + std::min<int>(1 + hy[y], hy[y | needy]));
          best = std::min<int>(best, 1 + hx[s | needx] + hy[y]);
        }
        dz[f] = std::min<int>(dz[f], initial + best);
      }
    }
    // Fewer occupied or more purchased spokes furnish a valid upper bound.
    for (U k = 1; k < 64; k *= 2)
      for (U b = 0; b < 64; b++)
        for (U f = 0; f < 64; f++) {
          auto &x = out[64 * b + f];
          if (b & k)
            x = std::min(x, out[64 * (b ^ k) + f]);
          if (!(f & k))
            x = std::min(x, out[64 * b + (f | k)]);
        }
    return out;
  }
};
int main(int argc, char **argv) {
  if (argc != 4)
    return 2;
  std::ofstream binary(argv[3], std::ios::binary);

  std::vector<M> shapes;
  std::ifstream cf(argv[1]);
  for (M m; cf >> m;)
    shapes.push_back(m);
  std::map<int,
           std::map<std::pair<U, U>, std::vector<std::tuple<int, int, int>>>>
      cases;
  std::ifstream f(argv[2]);
  int id, z, cross, k;
  U a, b;
  while (f >> id >> z >> cross >> k >> a >> b)
    cases[k][{a, b}].push_back({id, z, cross});
  std::map<U, Table> cached;
  auto table = [&](U code) -> const Table & {
    auto [it, fresh] = cached.try_emplace(code);
    if (fresh) {
      Wing w(code);
      for (U i = 0; i < 4096; i++)
        it->second[i] = w.flex(i / 64, i % 64);
    }
    return it->second;
  };
  int progress = 0;
  for (const auto &[idx, entries] : cases) {
    Core h(shapes[idx]);
    for (const auto &[ab, rows] : entries) {
      Table menu = h.menu(table(ab.first), table(ab.second));
      binary.write(reinterpret_cast<const char *>(menu.data()), menu.size());

      for (auto [i, j, c] : rows)
        std::cout << i << ' ' << j << ' ' << c << ' ' << progress << ' ' << idx
                  << '\n';
      progress++;
    }
  }
  if (!binary || progress == 0)
    return 3;
  std::cerr << progress << " distinct endpoint profiles" << std::endl;
}
