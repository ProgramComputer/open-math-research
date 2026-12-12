#include "wing.hpp"
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <vector>
using Row = std::array<signed char, 4096>;
using Mask = std::vector<uint64_t>;
unsigned contacts(const Wing &w) {
  unsigned t = 0;
  for (int j = 0; j < 6; j++) {
    int d = 0;
    for (U v : w.adj)
      d += (v >> (3 + j)) & 1;
    t |= d << (2 * j);
  }
  return t;
}
std::array<int, 6> link_degrees(std::uint64_t m) {
  U g[11] = {};
  for (int i = 0, k = 0; i < 11; i++)
    for (int j = i + 1; j < 11; j++, k++)
      if (m >> k & 1) {
        g[i] |= 1u << j;
        g[j] |= 1u << i;
      }
  const int an[] = {3, 4, 7, 8, 9, 10};
  std::array<int, 6> d;
  for (int j = 0; j < 6; j++)
    d[j] = std::popcount(g[2] & g[an[j]]);
  return d;
}
int main(int argc, char **argv) {
  if (argc != 4)
    return 1;
  std::ifstream ff(argv[1], std::ios::binary), rf(argv[2]), cf(argv[3]);
  Row tmp;
  std::vector<Row> all;
  while (ff.read(reinterpret_cast<char *>(tmp.data()), 4096))
    all.push_back(tmp);
  std::vector<std::uint64_t> shapes;
  for (std::uint64_t m; cf >> m;)
    shapes.push_back(m);
  std::vector<int> model(all.size(), -1);
  int i, j, c, k, s;
  while (rf >> i >> j >> c >> k >> s) {
    if (model.at(k) != -1 && model.at(k) != s)
      return 3;
    model.at(k) = s;
  }
  unsigned n = all.size(), N = (n + 63) / 64;
  Mask alive(N, 0);
  for (U t = 0; t < n; t++) {
    if (model[t] < 0)
      return 3;
    alive[t / 64] |= uint64_t(1) << (t % 64);
  }
  // legal indexes the six counts of additional pages, with two bits per count.
  // sets is the bitset of endpoints affordable at a boundary and wing price.
  std::vector<Mask> legal(4096, Mask(N)), sets(7 * 4096, Mask(N));
  std::vector<int> C(7 * 4096);
  for (U t = 0; t < n; t++) {
    auto d = link_degrees(shapes.at(model[t]));
    for (U code = 0; code < 4096; code++) {
      bool ok = true;
      for (int h = 0; h < 6; h++) {
        int v = d[h] + ((code >> (2 * h)) & 3);
        ok &= (2 <= v && v <= 5);
      }
      if (ok)
        legal[code][t / 64] |= uint64_t(1) << (t % 64);
    }
    for (U j = 0; j < 4096; j++)
      for (int w = -3; w <= 3 && w <= -all[t][j]; w++) {
        sets[j * 7 + w + 3][t / 64] |= uint64_t(1) << (t % 64);
        C[j * 7 + w + 3]++;
      }
  }
  std::vector<U> codes;
  for (U a = 0; a < 64; a++)
    for (U b = a; b < 64; b++)
      for (U c = b; c < 64; c++)
        for (U g = 0; g < 8; g++) {
          U code = a | (b << 6) | (c << 12) | (g << 18);
          Wing w(code);
          bool ok = true;
          for (U v : w.adj) {
            int d = std::popcount(v);
            if (d == 1 || d > 5)
              ok = false;
          }
          if (ok)
            codes.push_back(code);
        }
  std::shuffle(codes.begin(), codes.end(), std::mt19937(266));
  std::vector<long> priority(4096);
  for (U t = 0; t < 75; t++) {
    Wing w(codes[t]);
    for (U j = 0; j < 4096; j++)
      priority[j] += C[j * 7 + 3 + w.flex(j / 64, j % 64)];
  }
  std::vector<U> keys(4096);
  std::iota(keys.begin(), keys.end(), 0);
  std::sort(keys.begin(), keys.end(),
            [&](U x, U y) { return priority[x] > priority[y]; });
  std::vector<int> witness(n, -1);
  Mask mask(N);
  unsigned seen = 0, failed = 0;
  long long tries = 0;
  for (U code : codes) {
    Wing w(code);
    auto &can = legal[contacts(w)];
    for (U k = 0; k < N; k++)
      mask[k] = can[k] & alive[k];
    for (U j : keys) {
      if (!C[j * 7])
        continue;
      ++tries;
      auto &hit = sets[j * 7 + 3 + w.flex(j / 64, j % 64)];
      uint64_t left = 0;
      for (U k = 0; k < N; k++) {
        mask[k] &= ~hit[k];
        left |= mask[k];
      }
      if (!left)
        break;
    }
    for (U k = 0; k < N; k++) {
      for (auto z = mask[k]; z; z &= z - 1)
        witness[64 * k + std::countr_zero(z)] = code;
      failed += std::popcount(mask[k]);
      alive[k] &= ~mask[k];
    }
    ++seen;
  }
  for (U t = 0; t < n; t++)
    std::cout << t << ' ' << witness[t] << '\n';
  if (!n || seen != 208944)
    return 4;
  std::cerr << "pivot wings " << seen << " root profiles " << n << " failed "
            << failed << " lookups " << tries << '\n';
}
