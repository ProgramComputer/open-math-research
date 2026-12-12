#include "single-center.hpp"
#include <cstdint>
#include <fstream>
#include <map>
#include <string>
static bool compatible(const Graph &g) {
  if (!admissible(g))
    return false;
  unsigned occupied = 0;
  for (int a = 0; a < 11; a++) {
    V above = g[a] & ~(bit(a + 1) - 1);
    for (V bs = above; bs; bs &= bs - 1) {
      int b = first(bs);
      auto shared = above & g[b] & ~(bit(b + 1) - 1);
      for (V cs = shared; cs; cs &= cs - 1) {
        int c = first(cs);
        V ds = shared & g[c] & ~(bit(c + 1) - 1);
        for (; ds; ds &= ds - 1) {
          V clique = bit(a) | bit(b) | bit(c) | bit(first(ds));
          if (clique & occupied)
            return false;
          occupied |= clique;
        }
      }
    }
  }
  return true;
}

int main(int argc, char **argv) {
  int kind = std::stoi(argv[1]);
  int count = kind == 4 ? 4 : 3;
  const unsigned lim = 1u << 21;
  std::vector<bool> seen(lim);
  std::array<std::pair<int, int>, 21> pairs{};
  int label[7][7] = {};
  for (int a = 0, pos = 0; a < 7; a++)
    for (int b = 0; b < a; b++, pos++) {
      label[a][b] = label[b][a] = pos;
      pairs[pos] = {a, b};
    }
  std::vector<std::array<std::array<unsigned, 128>, 3>> maps;
  for (int u = 0; u < 6; u++) {
    if (u == count - 1)
      continue;
    std::array<int, 7> p = {0, 1, 2, 3, 4, 5, 6};
    std::swap(p[u], p[u + 1]);
    std::array<std::array<unsigned, 128>, 3> tab{};
    for (int j = 0; j < 21; j++) {
      auto [a, b] = pairs[j];
      for (int v = 0; v < 128; v++)
        if (v & (1 << (j % 7)))
          tab[j / 7][v] |= 1u << label[p[a]][p[b]];
    }
    maps.push_back(tab);
  }
  Graph base{};
  for (int a = 0; a < 4; a++)
    for (int b = 0; b < a; b++)
      set_edge(base, a, b);
  if (kind != 3 && kind != 4)
    return 1;
  for (int i = 0; i < count; i++)
    set_edge(base, i, 4 + i);
  int total = 0, keep = 0, reducible = 0;
  for (unsigned m = 0; m < lim; m++) {
    if (seen[m])
      continue;
    std::vector<unsigned> orb = {m};
    seen[m] = true;
    for (size_t i = 0; i < orb.size(); i++)
      for (const auto &tab : maps) {
        auto v = orb[i];
        auto x = tab[0][v & 127] | tab[1][(v >> 7) & 127] | tab[2][v >> 14];
        if (!seen[x]) {
          orb.push_back(x);
          seen[x] = true;
        }
      }
    total++;
    Graph g = base;
    for (int j = 0; j < 21; j++)
      if (m & bit(j)) {
        auto [a, b] = pairs[j];
        set_edge(g, 4 + a, 4 + b);
      }
    if (!compatible(g))
      continue;
    std::vector<Tri> tris;
    for (int a = 0; a < 11; a++)
      for (int b = 0; b < a; b++)
        if (edge(g, a, b))
          for (int c = 0; c < b; c++)
            if (edge(g, a, c) && edge(g, b, c))
              tris.push_back({a, b, c});
    Witness wit;
    if (single(g, tris, 0, 0, true, wit)) {
      verify(g, wit);
      reducible++;
      continue;
    }
    keep++;
    std::cout << m << " " << orb.size() << "\n";
  }
  std::cerr << total << " total, " << reducible << " single, " << keep
            << " remaining\n";
}
