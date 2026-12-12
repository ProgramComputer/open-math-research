// Use one minimum hitting-set oracle for all packs and boundary states of a
// wing. The obligation hypergraph contains every triangle, including all outer
// triangles.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using U = uint32_t;
using M = uint64_t;
using Table = std::array<signed char, 256>;
constexpr M bm(int j) { return M(1) << j; }
void need(bool v, const char *m) {
  if (!v)
    throw std::runtime_error(m);
}
struct P {
  M edges, affected;
  int size, anchors;
};
struct Wing {
  std::array<std::array<M, 10>, 10> e{};
  std::array<M, 64> through{};
  std::array<M, 16> anchor{}, hit_anchor{};
  std::array<M, 4> tips{};
  M rims = 0;
  std::vector<M> tri;
  std::vector<P> packs;
  std::unordered_map<M, int> minimum;
  M hit(M x) const {
    M v = 0;
    for (; x; x &= x - 1)
      v |= through[std::countr_zero(x)];
    return v;
  }
  Wing(U code) {
    unsigned n = 0;
    auto add = [&](int a, int b) { e[a][b] = e[b][a] = bm(n++); };
    for (int a = 0; a < 5; a++)
      for (int b = a + 1, h = 20 + ((9 - a) * a) / 2; b < 5; b++, h++)
        if (code >> h & 1)
          add(a, b);
    for (int a = 0; a < 5; a++)
      for (int b = 0; b < 4; b++)
        if (code >> (4 * a + b) & 1) {
          add(a, 5 + b);
          tips[b] |= e[a][5 + b];
        }
    rims = bm(n) - 1;
    for (int i = 0; i < 9; i++) {
      bool live = i >= 5 ||
                  std::any_of(e[i].begin(), e[i].end(), [](M x) { return x; });
      if (live)
        add(i, 9);
    }
    for (int a = 0; a < 10; a++)
      for (int b = a + 1; b < 10; b++)
        for (int c = b + 1; c < 10; c++)
          if (e[a][b] && e[a][c] && e[b][c]) {
            need(tri.size() < 64, "triangle mask overflow");
            M t = e[a][b] | e[a][c] | e[b][c];
            for (M s = t; s; s &= s - 1)
              through[std::countr_zero(s)] |= bm(tri.size());
            tri.push_back(t);
          }
    for (int k = 0; k < 16; k++) {
      for (int a = 0; a < 4; a++)
        if (k >> a & 1)
          anchor[k] |= e[5 + a][9];
      hit_anchor[k] = hit(anchor[k]);
    }
    auto extend = [&](auto &&self, int first, M used, int size) -> void {
      int a = 0;
      for (int j = 0; j < 4; j++)
        if (used & e[j + 5][9])
          a |= 1 << j;
      packs.push_back({used, hit(used), size, a});
      for (int i = first; i < (int)tri.size(); i++)
        if (!(tri[i] & used))
          self(self, i + 1, used | tri[i], size + 1);
    };
    extend(extend, 0, 0, 0);
    minimum[0] = 0;
  }
  int tau(M uncovered) {
    auto it = minimum.find(uncovered);
    if (it != minimum.end())
      return it->second;
    M t = tri[std::countr_zero(uncovered)];
    int n = 63;
    for (M s = t; s; s &= s - 1)
      n = std::min(n, 1 + tau(uncovered & ~through[std::countr_zero(s)]));
    return minimum[uncovered] = n;
  }
  Table prices(int t, int role) {
    // -1 means ordinary, 0 spectator, 1 exposing.
    Table out;
    out.fill(63);
    M fixed = role == 0 ? tips[t] : 0,
      unmarkable = role == 1 ? (rims & ~tips[t]) : rims;
    for (auto p : packs) {
      M bought = fixed | (p.edges & unmarkable), unpaid = ~hit(bought);
      int base = std::popcount(bought) - 2 * p.size;
      for (int b = 0; b < 16; b++)
        if (!(b & p.anchors)) {
          M target = (p.affected | hit_anchor[b]) & unpaid;
          for (int f = 0; f < 16; f++)
            if (base < out[16 * b + f]) {
              int value = base + tau(target & ~hit_anchor[f]);
              out[16 * b + f] = std::min<int>(out[16 * b + f], value);
            }
        }
    }
    return out;
  }
};
int main(int argc, char **argv) {
  bool generate = argc == 6 && std::string(argv[5]) == "--generate";
  need(generate || argc == 5,
       "arguments: data-dir first end ordinary-output [--generate]");
  std::string h = argv[1];
  int first = std::stoi(argv[2]), end = std::stoi(argv[3]);
  std::ifstream rep(h + "/reps.bin", std::ios::binary);
  rep.seekg(4 * first);
  std::ofstream dst(argv[4], std::ios::binary);
  std::ifstream table;
  std::ofstream emitted;
  for (int i = first; i < end; i++) {
    if (i == first || i % 500 == 0) {
      std::string filename =
          h + "/prices-" + std::to_string(i - i % 500) + ".bin";
      if (generate) {
        need(i % 500 == 0, "generation must start on a chunk boundary");
        emitted.close();
        emitted.open(filename, std::ios::binary);
        need(bool(emitted), "cannot create protected prices");
      } else {
        table.close();
        table.open(filename, std::ios::binary);
        table.seekg(2048 * (i % 500));
      }
    }
    U code;
    need(bool(rep.read((char *)&code, 4)), "missing representative");
    Wing w(code);
    Table ordinary = w.prices(0, -1);
    dst.write((char *)ordinary.data(), ordinary.size());
    for (int t = 0; t < 4; t++)
      for (int role = 0; role < 2; role++) {
        Table ours = w.prices(t, role), expected;
        if (generate) {
          for (auto &v : ours)
            v -= std::popcount(w.tips[t]);
          emitted.write((char *)ours.data(), 256);
          need(bool(emitted), "failed writing protected prices");
          continue;
        }
        need(bool(table.read((char *)expected.data(), 256)),
             "truncated auxiliary table");
        for (int k = 0; k < 256; k++)
          if (ours[k] - std::popcount(w.tips[t]) != expected[k]) {
            std::cerr << "price discrepancy " << i << " " << code << " " << t
                      << " " << role << " " << k << " " << int(ours[k]) << " "
                      << int(expected[k]) << "\n";
            return 2;
          }
      }
    if ((i + 1) % 5000 == 0)
      std::cerr << "checked up to " << i + 1 << "\n";
  }
  std::cout << "independent representative prices " << first << ".." << end
            << (generate ? " regenerated\n" : " agree\n");
}
