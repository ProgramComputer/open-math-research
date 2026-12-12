// Fix the bought spokes first and determine the largest permissible matching.
#ifdef NDEBUG
#error Run with assertions enabled.
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>
using S = unsigned;
using G = std::array<S, 7>;
int first(S x) { return std::countr_zero(x); }
int pop(S x) { return std::popcount(x); }
S bit(int i) { return 1u << i; }
struct Triangle {
  int a, b, c;
};
struct Solver {
  std::vector<Triangle> triangles;
  std::array<int, 256> best;
  static int matching(const G &g, S available, std::array<int, 128> &memo) {
    if (memo[available] >= 0)
      return memo[available];
    int a = first(available);
    S left = available ^ bit(a);
    int val = matching(g, left, memo);
    for (S ns = g[a] & left; ns; ns &= ns - 1)
      val = std::max(val, 1 + matching(g, left ^ bit(first(ns)), memo));
    return memo[available] = val;
  }
  void rims(G g, int from, int count) {
    std::array<int, 128> memo;
    memo.fill(-1);
    memo[0] = 0;
    for (S bought = 0; bought < 128; bought++) {
      S free = bought, paired = 0, exposed = 0;
      for (int x = 0; x < 7; x++)
        if (!(bought & bit(x))) {
          S ns = g[x] & ~bought;
          if (!ns)
            free |= bit(x);
          else {
            exposed |= bit(x);
            if (pop(ns) == 1 && (g[first(ns)] & ~bought) == bit(x))
              paired |= bit(x);
          }
        }
      for (int o = 0; o < 16; o++) {
        if (o & exposed)
          continue;
        int matched = pop(paired) / 2 + matching(g, free & ~o, memo);
        for (int f = bought & 15;; f = (f - 1) & bought & 15) {
          // Exactly these four designated spokes may be prepaid. Any additional
          // selected spokes in "bought" are paid in this wing.
          auto &v = best[16 * o + f];
          v = std::min(v, pop(bought) - pop(f) + count - matched);
          if (!f)
            break;
        }
      }
    }
    for (int i = from; i < (int)triangles.size(); i++) {
      auto [a, b, c] = triangles[i];
      if (!(g[a] & bit(b)) || !(g[b] & bit(c)) || !(g[c] & bit(a)))
        continue;
      auto h = g;
      h[a] ^= bit(b) | bit(c);
      h[b] ^= bit(c) | bit(a);
      h[c] ^= bit(a) | bit(b);
      rims(h, i + 1, count + 1);
    }
  }
  Solver(S m) {
    best.fill(20);
    G g{};
    for (int a = 0, i = 0; a < 7; a++)
      for (int b = 0; b < a; b++, i++)
        if (m & bit(i)) {
          g[a] |= bit(b);
          g[b] |= bit(a);
        }
    for (int a = 0; a < 7; a++)
      for (int b = 0; b < a; b++)
        for (int c = 0; c < b; c++)
          if ((g[a] & bit(b)) && (g[b] & bit(c)) && (g[c] & bit(a)))
            triangles.push_back({a, b, c});
    rims(g, 0, 0);
  }
};
int main() {
  unsigned m, w;
  while (std::cin >> m >> w) {
    Solver solve(m);
    std::cout << m << ' ' << w;
    for (auto v : solve.best)
      std::cout << ' ' << v;
    std::cout << '\n';
  }
}
