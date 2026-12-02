// Matching-first optimization for an endpoint with four common neighbors.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <utility>
#include <vector>

using Mask = unsigned;
using Pair = std::pair<int, int>;
using Profile = std::array<int, 256>;
using Contacts = std::array<Mask, 4>;
struct Matching {
  Mask edges = 0, vertices = 0;
};

struct PrivateCosts {
  int n;
  Mask full;
  std::vector<Pair> edges;
  std::array<std::array<int, 64>, 64> value{};

  PrivateCosts(int n, const std::array<Mask, 6> &graph)
      : n(n), full((1U << n) - 1) {
    for (int b = 0; b < n; b++)
      for (int a = 0; a < b; a++)
        if (graph[a] >> b & 1U)
          edges.push_back({a, b});
    // Enumerate all private triangle packings as used-edge masks.
    std::vector<Mask> packs = {0};
    std::vector<Matching> matches(1);
    for (int a = 0; a < n; a++)
      for (int b = a + 1; b < n; b++)
        for (int c = b + 1; c < n; c++) {
          Mask tri = 0;
          for (int e = 0; e < (int)edges.size(); e++) {
            auto [s, t] = edges[e];
            if ((s == a || s == b || s == c) && (t == a || t == b || t == c))
              tri |= 1U << e;
          }
          if (std::popcount(tri) != 3)
            continue;
          auto old = packs.size();
          for (std::size_t i = 0; i < old; i++)
            if (!(packs[i] & tri))
              packs.push_back(packs[i] | tri);
        }
    for (int e = 0; e < (int)edges.size(); e++) {
      auto [a, b] = edges[e];
      Mask vertices = (1U << a) | (1U << b);
      auto old = matches.size();
      for (std::size_t i = 0; i < old; i++)
        if (!(matches[i].vertices & vertices))
          matches.push_back(
              {matches[i].edges | (1U << e), matches[i].vertices | vertices});
    }
    for (auto &row : value)
      row.fill(100);
    for (Mask triangles : packs)
      for (auto m : matches) {
        if (triangles & m.edges)
          continue;
        int delta = std::popcount(triangles) / 3 - std::popcount(m.edges);
        Mask removed = triangles | m.edges;
        std::array<Mask, 6> residual{};
        for (int e = 0; e < (int)edges.size(); e++)
          if (!(removed >> e & 1U)) {
            auto [a, b] = edges[e];
            residual[a] |= 1U << b;
            residual[b] |= 1U << a;
          }
        // For Q forced to include R, its minimum length is
        // n-alpha(residual[P\R]).
        std::array<int, 64> alpha{};
        for (Mask s = 1; s <= full; s++) {
          Mask rest = s & (s - 1);
          int v = std::countr_zero(s);
          alpha[s] = std::max(alpha[rest], 1 + alpha[rest & ~residual[v]]);
        }
        Mask available = full ^ m.vertices;
        for (Mask R = 0; R <= full; R++)
          value[available][R] =
              std::min(value[available][R], delta + n - alpha[full ^ R]);
      }
    // value[A,R] permits all private matchings disjoint from the contact
    // endpoints A.
    for (Mask bit = 1; bit <= full; bit <<= 1)
      for (Mask mask = 0; mask <= full; mask++)
        if (!(mask & bit))
          for (Mask r = 0; r <= full; r++)
            value[mask][r] = std::min(value[mask][r], value[mask | bit][r]);
  }

  Profile profile(const Contacts &ct) const {
    Profile raw;
    raw.fill(100);
    Contacts left = ct;
    auto visit = [&](auto &&self, int c, Mask used, Mask matched) -> void {
      if (c < 4) {
        self(self, c + 1, used, matched);
        for (Mask avail = ct[c] & ~used; avail; avail &= avail - 1) {
          Mask bit = avail & -avail;
          left[c] ^= bit;
          self(self, c + 1, used | bit, matched | (1U << c));
          left[c] ^= bit;
        }
        return;
      }
      std::array<Mask, 16> required{};
      for (Mask open = 0; open < 16; open++) {
        if (open)
          required[open] =
              required[open & (open - 1)] | left[std::countr_zero(open)];
        int state = 16 * matched + (15 ^ open);
        raw[state] = std::min(raw[state], value[used][required[open]] -
                                              std::popcount(matched));
      }
    };
    visit(visit, 0, 0, 0);
    for (int bit = 16; bit <= 128; bit *= 2)
      for (int state = 0; state < 256; state++)
        if (state & bit)
          raw[state] = std::min(raw[state], raw[state ^ bit]);
    Profile result;
    for (int state = 0; state < 256; state++)
      result[state] = raw[state ^ 240];
    return result;
  }
};
