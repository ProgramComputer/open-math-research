#pragma once
#include "wing.hpp"
// Buy the matched rims. Other rim edges that require protection may instead
// buy either endpoint spoke, preserving cost and hitting the original triangle.
struct Selective {
  using Table = std::array<signed char, 256>;
  U adj[5]{}, ban[5]{}, active = 0;
  Table h;
  explicit Selective(U code) {
    Wing w(code);
    std::copy(w.adj.begin(), w.adj.end(), adj);
    active = w.live;
    h.fill(30);
    enumerate(0, 0, 0);
    // For an initial set F, every additional required anchor costs one.
    // Superset F is free; any absent required spoke is bought at unit cost.
    for (U b = 0; b < 16; b++) {
      auto *r = h.data() + 16 * b;
      for (U bit = 1; bit < 16; bit *= 2)
        for (U f = 0; f < 16; f++)
          if (!(f & bit)) {
            r[f] = std::min<int>(r[f], r[f | bit] + 1);
            r[f | bit] = std::min<int>(r[f | bit], r[f]);
          }
    }
  }
  void charge(U matched, U count) {
    U old = matched >> 5, priv = matched & 31;
    // S is the additional spokes that are not purchased. Unmatched rims at
    // a used private endpoint require coverage by a purchased endpoint.
    for (U s = active;; s = (s - 1) & active) {
      bool good = true;
      U always = 0, conditional = 0;
      for (U vs = s; vs; vs &= vs - 1) {
        U i = std::countr_zero(vs), rem = adj[i] & ~ban[i];
        if ((priv >> i) & 1) {
          if (rem & s) {
            good = false;
            break;
          }
          always |= rem >> 5;
        } else
          conditional |= rem >> 5;
      }
      if (good) {
        int base = std::popcount(active ^ s) - int(count);
        U free = 15 ^ old;
        for (U b = free;; b = (b - 1) & free) {
          U need = always | ((old | b) & conditional);
          auto &v = h[16 * b + need];
          v = std::min<int>(v, base);
          if (!b)
            break;
        }
      }
      if (!s)
        break;
    }
  }
  void enumerate(U i, U matched, U n) {
    if (i == 5) {
      charge(matched, n);
      return;
    }
    enumerate(i + 1, matched, n);
    if (matched & (1u << i))
      return;
    for (U opt = adj[i] & ~matched & ~((2u << i) - 1); opt; opt &= opt - 1) {
      U a = opt & -opt, j = std::countr_zero(a);
      ban[i] = a;
      if (j < 5)
        ban[j] = 1u << i;
      enumerate(i + 1, matched | a | (1u << i), n + 1);
      ban[i] = 0;
      if (j < 5)
        ban[j] = 0;
    }
  }
  int flex(U b, U f) const { return h[16 * b + f]; }
};
