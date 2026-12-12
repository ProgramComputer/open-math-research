#include "core.hpp"
#include <fstream>
#include <numeric>
#include <random>
using Word = uint64_t;
struct Role {
  int other;
  U first, second;
};
struct Pivot {
  U code;
  int order;
};
std::vector<Pivot> generate(int left, int right, int cross, long &padded) {
  std::vector<Pivot> list;
  for (int k = 0; k <= 4; k++) {
    std::array<U, 4> masks{};
    auto extend = [&](auto &&self, int i, U low, U code) -> void {
      if (i < k) {
        for (U row = low; row < 32; row++) {
          masks[i] = row;
          self(self, i + 1, row, code | (row << (5 * i)));
        }
        return;
      }
      for (int j = 0; j < 5; j++) {
        int d = (j < 3)
                    ? 2 + ((left >> j) & 1) + ((right >> j) & 1)
                    : 1 + cross + std::popcount(j == 3 ? (U)left : (U)right);
        for (int t = 0; t < k; t++)
          d += (masks[t] >> j) & 1;
        if (d < 2 || d > 5)
          return;
      }
      for (U edges = 0; edges < bit(k * (k - 1) / 2); edges++) {
        std::array<int, 4> d{};
        int h = 0;
        for (int t = 0; t < k; t++)
          d[t] = std::popcount(masks[t]);
        for (int v = 0; v < k; v++)
          for (int w = v + 1; w < k; w++, h++)
            if (edges & bit(h)) {
              d[v]++;
              d[w]++;
            }
        if (std::any_of(d.begin(), d.begin() + k,
                        [](int x) { return x < 2 || x > 5; }))
          continue;
        list.push_back({code | (edges << 20), k});
        int n = std::count(masks.begin(), masks.begin() + k, 0U), repeat = 1;
        for (int j = 1; j <= 4 - k; j++)
          repeat = repeat * (n + j) / j;
        padded += repeat;
      }
    };
    extend(extend, 0, 0, 0);
  }
  return list;
}
int main(int argc, char **argv) {
  if (argc != 4)
    return 1;
  int l = std::stoi(argv[1]), r = std::stoi(argv[2]),
      cross = std::stoi(argv[3]);
  std::vector<Role> roles;
  Role row;
  while (std::cin >> row.other >> row.first >> row.second)
    roles.push_back(row);
  if (roles.empty() || !std::cin.eof())
    throw std::runtime_error("invalid roles");
  std::map<int, Core> cores;
  std::map<U, Prices> table;
  auto wing_table = [&](U c) -> const Prices & {
    auto [it, inserted] = table.try_emplace(c);
    if (inserted) {
      Wing w(c);
      for (U key = 0; key < 1024; key++)
        it->second[key] = w.price(key >> 5, key & 31);
    }
    return it->second;
  };
  int N = roles.size(), words = (N + 63) / 64;
  using Masks = std::array<std::vector<Word>, 9>;
  std::array<Masks, 1024> accepted;
  std::array<std::array<int, 9>, 1024> counts{};
  for (auto &a : accepted)
    for (auto &b : a)
      b.resize(words);
  for (int i = 0; i < N; i++) {
    Role a = roles[i];
    auto [it, _] = cores.try_emplace(a.other, l, r, a.other, cross);
    auto m = it->second.combine(wing_table(a.first), wing_table(a.second));
    for (int key = 0; key < 1024; key++)
      for (int cost = -4; cost <= 4 && cost + m[key] <= 0; cost++) {
        accepted[key][cost + 4][i >> 6] |= Word(1) << (i & 63);
        counts[key][cost + 4]++;
      }
  }
  long padded = 0;
  auto domain = generate(l, r, cross, padded);
  std::array<long, 1024> weights{};
  // Order sufficient tests using a deterministic spread through actual compact
  // graphs.
  for (size_t t = 0; t < 97; t++) {
    const auto &p = domain[(domain.size() * t + domain.size() / 2) / 97];
    Wing w(p.code, p.order);
    for (int j = 0; j < 1024; j++)
      weights[j] += counts[j][w.price(j >> 5, j & 31) + 4];
  }
  std::vector<int> keys;
  for (int k = 0; k < 1024; k++)
    if (counts[k][0])
      keys.push_back(k);
  std::sort(keys.begin(), keys.end(),
            [&](int a, int b) { return weights[a] > weights[b]; });
  std::vector<Word> live(words, ~Word(0)), need(words);
  if (N % 64)
    live.back() = ~Word(0) >> (64 - (N % 64));
  std::vector<long> gap(N, -1);
  for (auto p : domain) {
    Wing w(p.code, p.order);
    need = live;
    for (int j : keys) {
      int cost = w.price(j >> 5, j & 31);
      if (cost < -4 || cost > 4)
        throw std::runtime_error("price range");
      const auto &hit = accepted[j][cost + 4];
      Word remains = 0;
      for (int n = 0; n < words; n++) {
        need[n] &= ~hit[n];
        remains |= need[n];
      }
      if (!remains)
        break;
    }
    for (int n = 0; n < words; n++) {
      for (Word s = need[n]; s; s &= s - 1)
        gap[64 * n + std::countr_zero(s)] = p.code * 8L + p.order;
      live[n] &= ~need[n];
    }
  }
  int failed = 0;
  for (int i = 0; i < N; i++) {
    if (gap[i] >= 0)
      failed++;
    std::cout << roles[i].other << ' ' << roles[i].first << ' '
              << roles[i].second << ' ' << gap[i] << '\n';
  }
  std::cerr << "contact " << l << "," << r << " cross " << cross << " roles "
            << N << " compact " << domain.size() << " padded " << padded
            << " universal " << N - failed << " failed " << failed << "\n";
}
