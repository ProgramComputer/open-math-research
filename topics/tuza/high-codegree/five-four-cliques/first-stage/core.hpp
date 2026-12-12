#pragma once
#include "wing.hpp"
#include <unordered_map>
#include <unordered_set>

using Prices = std::array<signed char, 1024>;
struct Signature {
  unsigned short a, b, c;
  signed char d;
};
struct Core {
  std::array<std::array<U, 9>, 9> edge{};
  std::vector<U> triangles;
  std::vector<Signature> records;
  U outside = 0;
  const int anchors[3][5] = {{3, 4, 5, 6, 7}, {3, 4, 5, 6, 8}, {3, 4, 5, 7, 8}};
  Core(int left, int right, int other, int cross) {
    U id = 0;
    auto add = [&](int a, int b) {
      if (a > b)
        std::swap(a, b);
      if (edge[a][b] || id >= 32)
        throw std::runtime_error("invalid core edge");
      U key = 1u << id++;
      edge[a][b] = edge[b][a] = key;
      if (a >= 3)
        outside |= key;
    };
    add(0, 1);
    for (int a = 2; a <= 6; a++) {
      add(0, a);
      add(1, a);
    }
    for (int a = 3; a <= 5; a++) {
      add(2, a);
      add(6, a);
    }
    add(0, 7);
    add(1, 8);
    add(2, 7);
    add(2, 8);
    for (int i = 0; i < 3; i++) {
      if (left & bit(i))
        add(i + 3, 7);
      if (right & bit(i))
        add(i + 3, 8);
    }
    if (other & 1)
      add(6, 7);
    if (other & 2)
      add(6, 8);
    if (cross)
      add(7, 8);
    for (int i = 0; i < 3; i++)
      for (int j = i + 1; j < 9; j++)
        for (int k = j + 1; k < 9; k++)
          if (edge[i][j] && edge[j][k] && edge[k][i])
            triangles.push_back(edge[i][j] | edge[j][k] | edge[k][i]);
    std::vector<U> covers{0}, packings{0};
    for (U triangle : triangles) {
      // Add one hyperedge to the transversal problem and minimize the new set
      // system.
      std::vector<U> expanded;
      for (U c : covers) {
        if (c & triangle)
          expanded.push_back(c);
        else
          for (U e = triangle; e; e &= e - 1)
            expanded.push_back(c | (e & -e));
      }
      std::sort(expanded.begin(), expanded.end(), [](U a, U b) {
        return std::make_pair(std::popcount(a), a) <
               std::make_pair(std::popcount(b), b);
      });
      expanded.erase(std::unique(expanded.begin(), expanded.end()),
                     expanded.end());
      covers.clear();
      for (U c : expanded)
        if (std::none_of(covers.begin(), covers.end(),
                         [c](U s) { return (c & s) == s; }))
          covers.push_back(c);
      int count = packings.size();
      for (int i = 0; i < count; i++)
        if (!(triangle & packings[i]))
          packings.push_back(triangle | packings[i]);
    }
    std::unordered_map<U, int> best;
    auto encode = [&](U edges) {
      U value = 0;
      for (int c = 0; c < 3; c++)
        for (int i = 0; i < 5; i++)
          if (edges & edge[c][anchors[c][i]])
            value |= bit(10 * c + i);
      return value;
    };
    std::vector<U> bought;
    for (U s : covers)
      bought.push_back(encode(s));
    for (U p : packings) {
      const U blocked = encode(p) << 5;
      for (std::size_t index = 0; index < covers.size(); index++) {
        const U key = blocked | bought[index];
        const int cost = std::popcount(covers[index] | (p & outside)) -
                         2 * (std::popcount(p) / 3);
        auto it = best.find(key);
        if (it == best.end() || it->second > cost)
          best[key] = cost;
      }
    }
    for (auto [key, d] : best)
      records.push_back({(unsigned short)(key & 1023),
                         (unsigned short)((key >> 10) & 1023),
                         (unsigned short)(key >> 20), (signed char)d});
  }
  Prices combine(const Prices &a, const Prices &b) const {
    Prices menu;
    menu.fill(42);
    for (auto s : records)
      menu[s.c] = std::min<int>(menu[s.c], s.d + a[s.a] + b[s.b]);
    return menu;
  }
};
