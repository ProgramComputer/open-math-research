// Full eleven-slot link of the center, including the other three core centers.
#pragma once
#include "../six-spikes/link.hpp"

inline incidence::Graph center_link(int spikes, int a, int b, int both,
                                    unsigned rim) {
  incidence::Graph g{};
  g.order = 11;
  auto add = [&](int i, int j) {
    g.neighbors[i] |= 1u << j;
    g.neighbors[j] |= 1u << i;
  };
  for (int i = 0; i < 3; i++)
    for (int j = i + 1; j < 5; j++)
      add(i, j);
  for (int i = 0; i < spikes; i++)
    add(i, 5 + i);
  int pos = 5 + spikes;
  for (int i = 0; i < a; i++)
    add(3, pos++);
  for (int i = 0; i < b; i++)
    add(4, pos++);
  for (int i = 0; i < both; i++) {
    add(3, pos);
    add(4, pos++);
  }
  for (int i = 5, k = 0; i < 11; i++)
    for (int j = i + 1; j < 11; j++, k++)
      if (rim & (1u << k))
        add(i, j);
  return g;
}
