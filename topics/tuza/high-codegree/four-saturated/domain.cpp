#include "../five-clique-saturated-edge/single-center.hpp"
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

  int count = argc - 1;
  std::array<unsigned, 7> mask{};
  for (int i = 0; i < count; i++)
    mask[i] = std::stoi(argv[i + 1]);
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

  std::array<int, 7> p = {0, 1, 2, 3, 4, 5, 6};
  do {
    // The incidence masks determine the possible relabelings of the
    // remaining four clique vertices via their column multisets.
    std::array<int, 4> a{}, b{};
    bool ok = true;
    for (int i = 0; i < 7; i++) {
      if ((i < count) != (p[i] < count))
        ok = false;
      for (int j = 0; j < 4; j++)
        if (mask[i] & bit(j)) {
          a[j] |= bit(i);
          b[j] |= bit(p[i]);
        }
    }
    if (!ok)
      continue;
    std::sort(a.begin(), a.end());
    std::sort(b.begin(), b.end());
    if (a != b)
      continue;
    std::array<std::array<unsigned, 128>, 3> tab{};
    for (int j = 0; j < 21; j++) {
      auto [a, b] = pairs[j];
      for (int v = 0; v < 128; v++)
        if (v & (1 << (j % 7)))
          tab[j / 7][v] |= 1u << label[p[a]][p[b]];
    }
    maps.push_back(tab);
  } while (std::next_permutation(p.begin(), p.end()));
  Graph base{};
  for (int a = 0; a < 4; a++)
    for (int b = 0; b < a; b++)
      set_edge(base, a, b);
  for (int i = 0; i < count; i++)
    for (int j = 0; j < 4; j++)
      if (mask[i] & bit(j))
        set_edge(base, j, 4 + i);
  int total = 0, keep = 0, reducible = 0;
  unsigned accounted = 0;
  for (unsigned m = 0; m < lim; m++) {
    if (seen[m])
      continue;
    std::vector<unsigned> orb = {m};
    seen[m] = true;
    for (const auto &tab : maps) {
      auto v = m;
      auto x = tab[0][v & 127] | tab[1][(v >> 7) & 127] | tab[2][v >> 14];
      if (!seen[x]) {
        orb.push_back(x);
        seen[x] = true;
      }
    }
    accounted += orb.size();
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
  assert(accounted == lim && keep > 0);
  std::cerr << total << " total, " << reducible << " single, " << keep
            << " remaining\n";
}
