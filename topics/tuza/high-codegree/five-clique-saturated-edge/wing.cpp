// Enumerate actual local packings, then test spoke covers in increasing order
// of cost.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
struct Packing {
  unsigned spokes, rims;
  int cost;
};
class Wing {
  std::array<unsigned, 128> incident{};
  std::vector<Packing> packs{{0, 0, 0}};
  std::unordered_map<unsigned, int> cover{{0, 0}};
  unsigned graph;
  int vertex_cover(unsigned need) {
    if (auto it = cover.find(need); it != cover.end())
      return it->second;
    int best = 7;
    for (unsigned s = 0; s < 128; s++)
      if (std::popcount(s) < best && !(need & ~incident[s]))
        best = std::popcount(s);
    return cover.emplace(need, best).first->second;
  }
  void append(Packing next) {
    const auto count = packs.size();
    for (std::size_t i = 0; i < count; i++) {
      auto p = packs[i];
      if (!(p.spokes & next.spokes) && !(p.rims & next.rims))
        packs.push_back(
            {p.spokes | next.spokes, p.rims | next.rims, p.cost + next.cost});
    }
  }

public:
  explicit Wing(unsigned mask) : graph(mask) {
    unsigned edge[7][7]{};
    for (unsigned a = 0, k = 0; a < 7; a++)
      for (unsigned b = 0; b < a; b++, k++) {
        edge[a][b] = edge[b][a] = (1u << k) & mask;
        if (edge[a][b]) {
          incident[1u << a] |= edge[a][b];
          incident[1u << b] |= edge[a][b];
          append({(1u << a) | (1u << b), edge[a][b], -1});
        }
      }
    for (unsigned s = 1; s < 128; s++)
      incident[s] = incident[s & (s - 1)] | incident[s & -s];
    for (int a = 0; a < 7; a++)
      for (int b = 0; b < a; b++)
        for (int c = 0; c < b; c++)
          if (edge[a][b] && edge[a][c] && edge[b][c])
            append({0, edge[a][b] | edge[a][c] | edge[b][c], 1});
  }
  int price(unsigned used, unsigned prepaid) {
    int best = std::popcount(used & ~prepaid);
    for (const auto &p : packs) {
      if ((p.spokes & used) || p.cost >= best)
        continue;
      auto demand =
          incident[used | p.spokes] & graph & ~p.rims & ~incident[prepaid];
      best = std::min(best, p.cost + vertex_cover(demand));
    }
    return best;
  }
};
int main(int argc, char **argv) {
  if (argc < 2)
    return 1;
  std::vector<int> states;
  for (int j = 1; j < argc; j++)
    states.push_back(std::stoi(argv[j]));
  unsigned m, orb;
  while (std::cin >> m >> orb) {
    Wing wing(m);
    std::cout << m;
    for (auto s : states)
      std::cout << ' ' << wing.price(s / 16, s % 16);
    std::cout << '\n';
  }
}
