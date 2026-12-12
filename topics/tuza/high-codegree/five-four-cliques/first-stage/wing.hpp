#pragma once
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
