// A rooted wing has two tips, s spikes and at most 6-s private vertices.
// A matching M of rim edges packs the centered triangles. An edge-disjoint
// family K of rim triangles may also be packed. All their rims are purchased.
#ifdef NDEBUG
#error Assertions must be enabled.
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>
using U = uint32_t;
using Row = std::vector<int>;
using Key = std::array<int, 7>;
int pop(U m) { return std::popcount(m); }
U bit(int i) { return U(1) << i; }
struct Packing {
  U spokes, rims;
  int charge;
};
struct Wing {
  U all = 0;
  std::array<U, 8> star{};
  std::array<U, 256> touch{};
  std::array<U, 28> ends{};
  std::array<std::array<int, 8>, 8> idx{};
  std::vector<Packing> choices, singles;
  std::unordered_map<U, int> cover;
  void add(int u, int v) {
    U e = bit(idx[u][v]);
    assert(!(e & all));
    all |= e;
    star[u] |= e;
    star[v] |= e;
  }
  Wing(int s, int a, int b, int z, int mask, Key &key) {
    key = {a, b, z, 0, 0, 0, 0};
    for (int u = 0, k = 0; u < 8; u++)
      for (int v = u + 1; v < 8; v++, k++) {
        idx[u][v] = idx[v][u] = k;
        ends[k] = bit(u) | bit(v);
      }
    for (int u = 0, k = 0; u < 6; u++)
      for (int v = u + 1; v < 6; v++, k++)
        if (mask & bit(k)) {
          add(2 + u, 2 + v);
          key[v < s ? 3 : u < s ? 4 : 5]++;
          if (u >= s && v < s + a + b + z)
            key[6]++;
        }
    int next = 2 + s;
    for (int j = 0; j < a; j++)
      add(0, next++);
    for (int j = 0; j < b; j++)
      add(1, next++);
    for (int j = 0; j < z; j++) {
      add(0, next);
      add(1, next++);
    }
    for (int i = 1; i < 256; i++)
      touch[i] = touch[i & (i - 1)] | star[std::countr_zero(U(i))];
    for (U ns = all; ns; ns &= ns - 1) {
      int i = std::countr_zero(ns);
      singles.push_back({ends[i], bit(i), -1});
    }
    for (int u = 0; u < 8; u++)
      for (int v = u + 1; v < 8; v++)
        for (int w = v + 1; w < 8; w++) {
          U t = bit(idx[u][v]) | bit(idx[v][w]) | bit(idx[u][w]);
          if ((all & t) == t)
            singles.push_back({0, t, 1});
        }
    choices.push_back({0, 0, 0});
    for (auto s : singles) {
      size_t n = choices.size();
      for (size_t i = 0; i < n; i++) {
        auto q = choices[i];
        if ((q.spokes & s.spokes) || (q.rims & s.rims))
          continue;
        choices.push_back(
            {q.spokes | s.spokes, q.rims | s.rims, q.charge + s.charge});
      }
    }
    std::sort(choices.begin(), choices.end(),
              [](auto l, auto r) { return l.charge < r.charge; });
    cover[0] = 0;
  }
  int mvc(U edges) {
    if (auto it = cover.find(edges); it != cover.end())
      return it->second;
    U incident = ends[std::countr_zero(edges)];
    int u = std::countr_zero(incident),
        v = std::countr_zero(incident & (incident - 1));
    return cover[edges] =
               1 + std::min(mvc(edges & ~star[u]), mvc(edges & ~star[v]));
  }
  int cost(int code) {
    U used = code >> 10, forbidden = (code >> 5) & 31, paid = code & 31;
    assert((used & forbidden) == used);
    U unpaid = all & ~touch[paid];
    int best = 9;
    for (auto q : choices) {
      if (q.charge >= best)
        break;
      if (q.spokes & forbidden)
        continue;
      U demand = (unpaid & ~q.rims) & touch[used | q.spokes];
      best = std::min(best, q.charge + mvc(demand));
    }
    return best;
  }
};
int transform(int code, const std::array<int, 3> &perm, int flip) {
  auto lift = [&](int x) {
    int y = flip ? ((x & 1) << 1) | ((x & 2) >> 1) : (x & 3);
    for (int i = 0; i < 3; i++)
      if (x & bit(2 + i))
        y |= bit(2 + perm[i]);
    return y;
  };
  return (lift(code >> 10) << 10) | (lift((code >> 5) & 31) << 5) |
         lift(code & 31);
}
int main(int argc, char **argv) {
  assert(argc == 3);
  int spikes = std::stoi(argv[2]);
  assert(0 <= spikes && spikes <= 3);
  std::ifstream source(argv[1]);
  assert(source);
  std::vector<Row> cols;
  int id, code;
  while (source >> id >> code) {
    cols.push_back({id, code});
  }
  std::map<int, int> where;
  std::array<std::vector<Row>, 2> actions;
  for (int flip : {0, 1})
    for (auto col : cols) {
      std::set<int> mids;
      std::array<int, 3> sigma{0, 1, 2};
      do {
        int q = transform(col[1], sigma, flip);
        int k = where.size();
        auto p = where.try_emplace(q, k);
        mids.insert(p.first->second);
      } while (std::next_permutation(sigma.begin(), sigma.begin() + spikes));
      actions[flip].emplace_back(mids.begin(), mids.end());
    }
  std::cerr << cols.size() << " symmetric columns, " << where.size()
            << " distinct oriented boundary conditions\n";
  int s, a, b, z, mask, seen = 0;
  std::map<Key, Row> env;
  while (std::cin >> s >> a >> b >> z >> mask) {
    assert(s == spikes);
    Key key;
    Wing w(s, a, b, z, mask, key);
    Row val(where.size());
    for (auto [q, k] : where)
      val[k] = w.cost(q);
    for (int flip : {0, 1}) {
      if (flip)
        std::swap(key[0], key[1]);
      auto &row = env.try_emplace(key, Row(cols.size(), -99)).first->second;
      for (int c = 0; c < int(cols.size()); c++)
        for (int k : actions[flip][c])
          row[c] = std::max(row[c], val[k]);
    }
    ++seen;
  }
  std::cerr << seen << " rooted orbits, " << env.size() << " groups\n";
  for (auto &[key, row] : env) {
    for (int x : key)
      std::cout << x << ' ';
    for (int x : row)
      std::cout << x << ' ';
    std::cout << '\n';
  }
}
