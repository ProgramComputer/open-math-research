// Compute the minimum additional selected-spoke cost minus matched rims.
// Branch on obstructions to the unpaid rims forming an admissible matching.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <climits>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <tuple>
#include <vector>
using U = unsigned;
using Roots = std::bitset<515>;
constexpr U bit(int i) { return 1U << i; }
struct Wing {
  std::array<U, 9> n{};
  U alive = 0;
  std::array<signed char, 512> maxmatch;
  std::array<std::array<signed char, 512>, 32> memo;
  Wing(U code, int k = 4) {
    unsigned id = 0;
    for (int v = 0; v < k; v++) {
      U row = (code >> (5 * v)) & 31;
      for (int a = 0; a < 5; a++)
        if (row & bit(a))
          add(v, a + 4);
    }
    for (int i = 0; i < k; i++)
      for (int j = i + 1; j < k; j++, id++)
        if (code & (bit(20 + id)))
          add(i, j);
    maxmatch.fill(-1);
    for (auto &a : memo)
      a.fill(99);
  }
  void add(int a, int b) {
    n[a] |= bit(b);
    n[b] |= bit(a);
    alive |= bit(a) | bit(b);
  }
  int match(U A) {
    if (!(A & 15))
      return 0;
    auto &s = maxmatch[A];
    if (s >= 0)
      return s;
    int v = std::countr_zero(A & 15);
    U rest = A ^ bit(v);
    int best = match(rest);
    for (U w = n[v] & rest; w; w &= w - 1)
      best = std::max(best, 1 + match(rest ^ (w & -w)));
    return s = best;
  }
  int cover(U B, U unpaid) {
    auto &result = memo[B][unpaid];
    if (result != 99)
      return result;
    U ends = 0, branch = 0;
    for (U s = unpaid; s; s &= s - 1) {
      int a = std::countr_zero(s);
      U neigh = n[a] & unpaid;
      if (!neigh)
        continue;
      U first = neigh & -neigh;
      if ((B << 4) & bit(a)) {
        branch = bit(a) | first;
        break;
      }
      if (neigh != first) {
        U others = neigh ^ first;
        branch = bit(a) | first | (others & -others);
        break;
      }
      ends |= bit(a);
    }
    if (!branch) {
      // Removing one more vertex from an admissible matching of forced
      // edges relaxes at most one edge, increasing the optimum by at most one.
      return result =
                 -std::popcount(ends) / 2 - match(alive & ~((B << 4) | ends));
    }
    int best = 20;
    for (U s = branch; s; s &= s - 1)
      best = std::min(best, 1 + cover(B, unpaid ^ (s & -s)));
    return result = best;
  }
  int price(U B, U F) { return cover(B, alive & ~(F << 4)); }
};
struct Term {
  U B, F;
  int limit;
  Roots rows;
};
int main() {
  int cross, count;
  while (std::cin >> cross >> count) {
    if (count != 515)
      throw std::runtime_error("rooted domain");
    std::map<std::tuple<U, U, int>, Roots> included;
    std::map<std::tuple<U, U, U>, int> prices;
    auto fixed = [&](U wings, U B, U F) {
      auto key = std::make_tuple(wings, B, F);
      auto it = prices.find(key);
      if (it != prices.end())
        return it->second;
      Wing g(wings);
      return prices[key] = g.price(B, F);
    };
    for (int i = 0; i < count; i++) {
      unsigned key, z, a, b, j;
      std::cin >> key >> z >> a >> b >> j;
      while (j--) {
        U b0, f0, b1, f1, b2, f2;
        int d;
        std::cin >> b0 >> f0 >> b1 >> f1 >> b2 >> f2 >> d;
        int cap = -d - fixed(a, b0, f0) - fixed(b, b1, f1);
        included[{b2, f2, cap}].set(i);
      }
    }
    if (!std::cin)
      throw std::runtime_error("truncated data");
    std::vector<Term> terms;
    for (auto &[key, bits] : included) {
      auto [b, f, d] = key;
      terms.push_back({b, f, d, bits});
    }
    std::sort(terms.begin(), terms.end(), [](const Term &a, const Term &b) {
      return a.rows.count() > b.rows.count();
    });
    long visited = 0, padded = 0, gaps = 0;
    std::array<long, 5> by_order{};
    // All active private vertices are explicitly present; identical contact
    // masks are kept in each possible internal labelled graph.
    for (int k = 0; k <= 4; k++) {
      std::array<U, 4> rows{};
      auto visit = [&](auto &&self, int i, U prev, U code) -> void {
        if (i < k) {
          for (U row = prev; row < 32; ++row) {
            rows[i] = row;
            self(self, i + 1, row, code | (row << (5 * i)));
          }
          return;
        }
        const int base[5] = {3, 3, 2, 1 + cross, 3 + cross};
        for (int t = 0; t < 5; t++) {
          int d = base[t];
          for (int s = 0; s < k; s++)
            d += (rows[s] >> t) & 1;
          if (d < 2 || d > 5)
            return;
        }
        int slots = k * (k - 1) / 2;
        for (U m = 0; m < bit(slots); m++) {
          U combined = code | (m << 20);
          // Test fresh degrees before clearing the memo for this graph.
          std::array<int, 4> deg{};
          int j = 0;
          for (int v = 0; v < k; v++)
            deg[v] = std::popcount(rows[v]);
          for (int v = 0; v < k; v++)
            for (int w = v + 1; w < k; w++, j++)
              if (m & bit(j)) {
                deg[v]++;
                deg[w]++;
              }
          if (std::any_of(deg.begin(), deg.begin() + k,
                          [](int d) { return d < 2 || d > 5; }))
            continue;
          visited++;
          ++by_order[k];
          const auto active_zero =
              std::count(rows.begin(), rows.begin() + k, 0U);
          // Insert 4-k unused slots among the slots with a zero anchor mask.
          int ways = 1;
          for (int j = 1; j <= 4 - k; ++j)
            ways = ways * (active_zero + j) / j;
          padded += ways;
          Wing g(combined, k);
          Roots covered;
          for (const auto &term : terms)
            if ((term.rows & ~covered).any()) {
              if (g.price(term.B, term.F) <= term.limit)
                covered |= term.rows;
              if (covered.all())
                break;
            }
          if (!covered.all()) {
            gaps++;
            if (gaps == 1)
              std::cerr << "gap " << k << " " << code << " " << m << " "
                        << covered.count() << "\n";
          }
        }
      };
      visit(visit, 0, 0, 0);
    }
    std::cout << cross << " " << count << " " << terms.size() << " " << visited
              << " " << gaps << " " << padded;
    for (long count : by_order)
      std::cout << " " << count;
    std::cout << "\n" << std::flush;
    if (gaps)
      return 2;
  }
}
