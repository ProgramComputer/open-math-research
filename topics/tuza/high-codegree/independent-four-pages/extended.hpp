#pragma once
#include "wing.hpp"
#include <vector>
struct Extended {
  std::vector<Wing> options;
  std::array<signed char, 256> cache;
  explicit Extended(U code) {
    options.emplace_back(code);
    cache.fill(12);
    U bits[9][9]{};
    for (int i = 0, k = 0; i < 5; i++) {
      for (int j = i + 1; j < 5; j++, k++)
        bits[i][j] = bits[j][i] = 1u << (20 + k);
      for (int j = 0; j < 4; j++)
        bits[i][5 + j] = bits[5 + j][i] = 1u << (4 * i + j);
    }
    for (int i = 0; i < 5; i++)
      for (int j = i + 1; j < 5; j++)
        for (int k = j + 1; k < 9; k++) {
          U a = bits[i][j], b = bits[j][k], c = bits[i][k];
          if ((a & code) && (b & code) && (c & code))
            options.emplace_back(code & ~(a | b | c));
        }
  }
  int flex(U b, U f) {
    auto &v = cache[16 * b + f];
    if (v != 12)
      return v;
    int best = options.front().flex(b, f);
    for (size_t i = 1; i < options.size(); i++)
      best = std::min(best, 1 + options[i].flex(b, f));
    return v = best;
  }
};
