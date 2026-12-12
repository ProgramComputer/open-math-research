#include "extended.hpp"
#include "link.hpp"
#include "selective.hpp"
#include <fstream>
#include <string>
#include <unordered_set>
int main(int argc, char **argv) {
  if (argc != 3)
    return 1;
  std::ifstream keys_file(argv[2]);
  std::vector<U> keys;
  for (U k; keys_file >> k;)
    keys.push_back(k);
  if (keys.empty() || keys.back() != 260)
    return 2;
  std::ofstream out(argv[1], std::ios::binary);
  std::unordered_set<std::string> projections;
  unsigned all = 0, no = 0, cone = 0, live = 0;
  for (U a = 0; a < 16; a++)
    for (U b = a; b < 16; b++)
      for (U c = b; c < 16; c++)
        for (U d = c; d < 16; d++)
          for (U e = d; e < 16; e++) {
            U base = a | (b << 4) | (c << 8) | (d << 12) | (e << 16);
            std::array<int, 4> contacts{};
            bool allowed = true;
            for (auto v : {a, b, c, d, e})
              for (int i = 0; i < 4; i++)
                contacts[i] += (v >> i) & 1;
            for (int i = 0; i < 4; i++)
              if (contacts[i] > 3 - (i < 2))
                allowed = false;
            if (!allowed)
              continue;
            for (U bits = 0; bits < 1024; bits++) {
              U code = base | (bits << 20);
              Wing w(code);
              bool ok = true;
              for (U adj : w.adj) {
                int n = std::popcount(adj);
                if (n == 1 || n > 5)
                  ok = false;
              }
              if (!ok)
                continue;
              ++all;
              incidence::Graph g{};
              g.order = 11;
              auto edge = [&](U i, U j) {
                g.neighbors[i] |= 1u << j;
                g.neighbors[j] |= 1u << i;
              };
              edge(9, 10);
              for (U u = 5; u < 9; u++) {
                edge(u, 9);
                edge(u, 10);
              }
              edge(5, 6);
              U common = 0;
              for (U i = 0; i < 5; i++) {
                for (U v = w.adj[i]; v; v &= v - 1) {
                  U j = std::countr_zero(v);
                  if (i < j)
                    edge(i, j);
                }
                if (((w.adj[i] >> 5) & 3) == 3)
                  common |= 1u << i;
              }
              int rim_cost = std::popcount(common) + g.induced_edges(common);
              for (U v = 0; v < 11; v++)
                if (g.induced_edges(g.neighbors[v]) > 5)
                  ok = false;
              if (rim_cost > 2 || !ok) {
                ++no;
                continue;
              }
              if (incidence::full_component_reduction(g, 0)) {
                ++cone;
                continue;
              }
              ++live;
              Selective sw(code);
              Extended ew(code);
              std::string values;
              for (U k : keys) {
                int v = (k == 260) ? -rim_cost
                                   : std::min(sw.flex(k / 16, k % 16),
                                              ew.flex(k / 16, k % 16));
                if (k > 255 && k != 260)
                  return 3;
                if (v < -8 || v > 8)
                  return 4;
                values.push_back(char(8 + v));
              }
              if (projections.insert(values).second)
                out.write(values.data(), values.size());
            }
          }
  std::cerr << "all " << all << " local four-clique exclusions " << no
            << " single-center reductions " << cone << " retained " << live
            << " distinct projected prices " << projections.size() << std::endl;
  out.close();
  return out ? 0 : 5;
}
