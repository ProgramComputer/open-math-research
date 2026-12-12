// Five private neighbors with four labelled old spokes at the center.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
using U = unsigned;
struct Wing {
  std::array<U, 5> adj{};
  U live = 0, anc = 0;
  std::array<signed char, 512> mc;
  std::array<signed char, 256> costs;
  explicit Wing(U code) {
    for (unsigned j = 0; j < 5; j++)
      adj[j] = ((code >> (4 * j)) & 15) << 5;
    for (int i = 0, k = 0; i < 5; i++)
      for (int j = i + 1; j < 5; j++, k++)
        if (code >> (20 + k) & 1) {
          adj[i] |= 1u << j;
          adj[j] |= 1u << i;
        }
    for (int i = 0; i < 5; i++) {
      if (adj[i])
        live |= 1u << i;
      anc |= adj[i] >> 5;
    }
    mc.fill(-1);
    costs.fill(9);
  }
  int match(U avail) {
    if (!(avail & 31))
      return 0;
    auto &q = mc[avail];
    if (q >= 0)
      return q;
    auto v = std::countr_zero(avail & 31);
    auto rem = avail ^ (1u << v);
    int best = match(rem);
    for (auto a = adj[v] & rem; a; a &= a - 1)
      best = std::max(best, 1 + match(rem ^ (a & -a)));
    return q = best;
  }
  int flex(U b, U f) {
    auto &val = costs[16 * b + f];
    if (val != 9)
      return val;
    U avail = live | ((15 ^ b) << 5);
    int best = std::popcount(live) - match(avail);
    for (U q = 0; q < 32; q++) {
      if (q & ~live)
        continue;
      int n = std::popcount(q);
      if (n - match(avail) >= best)
        continue;
      U unhit = (live ^ q) | ((15 ^ f) << 5), free = avail;
      bool good = true;
      int mandatory = 0;
      for (U s = unhit & 31; s && good; s &= s - 1) {
        unsigned i = std::countr_zero(s);
        auto nb = adj[i] & unhit & ~((2u << i) - 1);
        if (!nb)
          continue;
        U ends = nb | (1u << i);
        if (!std::has_single_bit(nb) || (ends & free) != ends)
          good = false;
        else {
          free ^= ends;
          mandatory++;
        }
      }
      if (good)
        best = std::min(best, n - mandatory - match(free));
    }
    if (best > -match(avail))
      for (U extra = anc & ~f; extra; extra &= extra - 1)
        best = std::min(best, 1 + flex(b, f | (extra & -extra)));
    return val = best;
  }
};
