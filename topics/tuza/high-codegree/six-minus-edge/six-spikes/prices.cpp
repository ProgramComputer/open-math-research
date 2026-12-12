// Exact costs only for the states used in the product certificate.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using M = std::uint64_t;
using Key = std::array<int, 7>;
constexpr M bit(int i) { return M{1} << i; }
void require(bool condition, const char *s) {
  if (!condition)
    throw std::runtime_error(s);
}

struct Boundary {
  int occ, blocked, paid;
};
struct Wing {
  M e[9][9]{}, through[64]{}, rim = 0, anchor[32]{}, hit_anchor[32]{};
  std::vector<M> tri;
  std::unordered_map<M, int> memo;
  const std::vector<Boundary> &states;
  std::vector<int> cost;
  int nedges = 0;
  void add(int a, int b) { e[a][b] = e[b][a] = bit(nedges++); }
  M hit(M edges) const {
    M ans = 0;
    for (; edges; edges &= edges - 1)
      ans |= through[std::countr_zero(edges)];
    return ans;
  }
  int cover(M remaining) {
    if (auto it = memo.find(remaining); it != memo.end())
      return it->second;
    int best = 64;
    for (M edges = tri[std::countr_zero(remaining)]; edges; edges &= edges - 1)
      best = std::min(best,
                      1 + cover(remaining & ~through[std::countr_zero(edges)]));
    memo[remaining] = best;
    return best;
  }
  void price_pack(int first, M used, int size) {
    M purchased = used & rim;
    M touched = hit(used), unhit = ~hit(purchased);
    int base = std::popcount(purchased) - 2 * size;
    for (size_t i = 0; i < states.size(); i++) {
      auto state = states[i];
      if (base >= cost[i] || (anchor[state.blocked] & used))
        continue;
      M debts =
          (touched | hit_anchor[state.occ]) & unhit & ~hit_anchor[state.paid];
      cost[i] = std::min(cost[i], base + cover(debts));
    }
    for (int i = first; i < (int)tri.size(); i++)
      if (!(used & tri[i]))
        price_pack(i + 1, used | tri[i], size + 1);
  }
  Wing(int a, int b, int both, unsigned mask, const std::vector<Boundary> &st)
      : states(st), cost(st.size(), 64) {
    // Slots 0–2 are spikes, 3–5 private, 6 and 7 tips, 8 the center.
    for (int i = 0, k = 0; i < 6; i++)
      for (int j = i + 1; j < 6; j++, k++)
        if (mask & (1u << k))
          add(i, j);
    int n = 3;
    for (int i = 0; i < a; i++)
      add(n++, 6);
    for (int i = 0; i < b; i++)
      add(n++, 7);
    for (int i = 0; i < both; i++) {
      add(n, 6);
      add(n++, 7);
    }
    rim = bit(nedges) - 1;
    for (int i = 0; i < 8; i++) {
      bool live = i < 3 || i >= 6 ||
                  std::any_of(std::begin(e[i]), std::end(e[i]),
                              [](M x) { return x != 0; });
      if (live)
        add(i, 8);
    }
    for (int i = 0; i < 9; i++)
      for (int j = i + 1; j < 9; j++)
        for (int k = j + 1; k < 9; k++)
          if (e[i][j] && e[i][k] && e[j][k]) {
            require(tri.size() < 64, "triangle mask overflow");
            M t = e[i][j] | e[i][k] | e[j][k];
            for (M s = t; s; s &= s - 1)
              through[std::countr_zero(s)] |= bit(tri.size());
            tri.push_back(t);
          }
    for (int j = 0; j < 32; j++) {
      for (int k = 0; k < 5; k++)
        if (j & (1 << k))
          anchor[j] |= e[k < 2 ? 6 + k : k - 2][8];
      hit_anchor[j] = hit(anchor[j]);
    }
    memo[0] = 0;
    price_pack(0, 0, 0);
  }
};

int main(int argc, char **argv) {
  require(argc == 2, "pass states.tsv");
  std::ifstream st(argv[1]);
  int id, code;
  std::vector<Boundary> states;
  // Maximize each certified coordinate over all six actual spike relabelings.
  // Both orders of the two tips must yield correctly oriented coordinates.
  std::map<int, int> index;
  std::vector<std::array<std::vector<int>, 2>> images;
  while (st >> id >> code) {
    images.emplace_back();
    for (int swap = 0; swap < 2; swap++) {
      std::array<int, 3> p{0, 1, 2};
      do {
        auto rename = [&](int x) {
          int v = swap ? ((x & 1) << 1) | ((x & 2) >> 1) : x & 3;
          for (int j = 0; j < 3; j++)
            if (x & (4 << j))
              v |= 4 << p[j];
          return v;
        };
        int o = rename(code >> 10), b = rename(code >> 5 & 31),
            f = rename(code & 31);
        require((o & b) == o, "occupied but unblocked spoke");
        auto [it, inserted] =
            index.try_emplace((o * 32 + b) * 32 + f, states.size());
        if (inserted)
          states.push_back({o, b, f});
        images.back()[swap].push_back(it->second);
      } while (std::next_permutation(p.begin(), p.end()));
    }
  }
  require(images.size() == 45, "wrong state list");
  std::map<Key, std::vector<int>> maxima;
  std::map<Key, int> count;
  int s, a, b, z;
  unsigned mask;
  long raw = 0;
  while (std::cin >> s >> a >> b >> z >> mask) {
    if (s != 3)
      continue;
    Wing w(a, b, z, mask, states);
    for (int swap = 0; swap < 2; swap++) {
      Key k{swap ? b : a, swap ? a : b, z, 0, 0, 0, 0};
      int contacts = 3 + a + b + z;
      for (int i = 0; i < 6; i++)
        for (int j = i + 1; j < 6; j++)
          if (w.e[i][j]) {
            if (j < 3)
              k[3]++;
            else if (i < 3)
              k[4]++;
            else {
              k[5]++;
              if (j < contacts)
                k[6]++;
            }
          }
      auto [it, inserted] = maxima.try_emplace(k);
      auto &row = it->second;
      if (inserted)
        row.assign(images.size(), -100);
      for (size_t j = 0; j < row.size(); j++)
        for (int v : images[j][swap])
          row[j] = std::max(row[j], w.cost[v]);
      count[k]++;
    }
    raw++;
  }
  require(raw == 54596, "raw domain mismatch");
  for (auto &[k, v] : maxima) {
    for (int a : k)
      std::cout << a << ' ';
    std::cout << count[k];
    for (int c : v)
      std::cout << ' ' << c;
    std::cout << '\n';
  }
}
