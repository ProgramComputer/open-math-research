#ifdef NDEBUG
#error The independent certificate checks require assertions.
#endif
// Exhaustive local certificates for one zero-spike wing with two named tips.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using U = std::uint64_t;
U bit(int i) { return U{1} << i; }
int pop(U i) { return std::popcount(i); }
int first(U i) { return std::countr_zero(i); }
struct Record {
  int charge = 100;
  U used = 0, selection = 0;
};
struct Local {
  U E[9][9]{}, tip[2]{}, rim = 0;
  int ne = 0;
  std::vector<U> T;
  std::array<U, 64> on{};
  std::unordered_map<U, U> memo;
  std::array<Record, 16> best;
  void add(int u, int v) {
    assert(!E[u][v] && ne < 64);
    E[u][v] = E[v][u] = bit(ne++);
  }
  Local(int a, int b, int z, int m) {
    std::vector<int> mask(6 - a - b - z, 0);
    mask.insert(mask.end(), a, 1);
    mask.insert(mask.end(), b, 2);
    mask.insert(mask.end(), z, 3);
    int id = 0;
    for (int u = 0; u < 6; u++)
      for (int v = u + 1; v < 6; v++, id++)
        if (m & (1 << id))
          add(u, v);
    for (int v = 0; v < 6; v++)
      for (int j = 0; j < 2; j++)
        if (mask[v] & (1 << j)) {
          add(v, 6 + j);
        }
    rim = bit(ne) - 1;
    for (int v = 0; v < 6; v++)
      if (std::any_of(std::begin(E[v]), std::end(E[v]),
                      [](U x) { return x != 0; }))
        add(v, 8);
    for (int i = 0; i < 2; i++) {
      add(6 + i, 8);
      tip[i] = E[6 + i][8];
    }
    for (int i = 0; i < 9; i++)
      for (int j = i + 1; j < 9; j++)
        for (int k = j + 1; k < 9; k++)
          if (E[i][j] && E[i][k] && E[j][k]) {
            U tri = E[i][j] | E[i][k] | E[j][k];
            assert(T.size() < 64);
            for (U e = tri; e; e &= e - 1)
              on[first(e)] |= bit(T.size());
            T.push_back(tri);
          }
    memo[0] = 0;
  }
  U affected(U edges) const {
    U hit = 0;
    for (; edges; edges &= edges - 1)
      hit |= on[first(edges)];
    return hit;
  }
  U cover(U todo) {
    auto it = memo.find(todo);
    if (it != memo.end())
      return it->second;
    U answer = ~U{0};
    // Each remaining triangle must purchase at least one of its three sides.
    for (U candidates = T[first(todo)]; candidates;
         candidates &= candidates - 1) {
      int edge = first(candidates);
      U selection = bit(edge) | cover(todo & ~on[edge]);
      if (pop(selection) < pop(answer))
        answer = selection;
    }
    return memo[todo] = answer;
  }
  U spokes(int mask) const {
    return (mask & 1 ? tip[0] : 0) | (mask & 2 ? tip[1] : 0);
  }
  void evaluate(U used, int n) {
    U must = used & rim;
    for (int b = 0; b < 4; b++)
      if (!(used & spokes(b))) {
        U target = affected(used | spokes(b)) & ~affected(must);
        for (int f = 0; f < 4; f++) {
          auto &entry = best[4 * b + f];
          int base = pop(must) - 2 * n;
          if (base >= entry.charge)
            continue;
          U selected = must | cover(target & ~affected(spokes(f)));
          int charge = pop(selected) - 2 * n;
          if (charge < entry.charge)
            entry = {charge, used, selected};
        }
      }
  }
  void packs(int i, U used, int n) {
    evaluate(used, n);
    for (; i < (int)T.size(); i++)
      if (!(used & T[i]))
        packs(i + 1, used | T[i], n + 1);
  }
  bool partition_into_triangles(U used) const {
    if (!used)
      return true;
    auto required = bit(first(used));
    for (auto t : T)
      if ((t & required) && (t & used) == t &&
          partition_into_triangles(used ^ t))
        return true;
    return false;
  }
  void verify() const {
    for (int k = 0; k < 16; k++) {
      const auto &e = best[k];
      U blocked = spokes(k / 4), pre = spokes(k % 4);
      assert(e.charge < 100 && !(e.used & blocked) && pop(e.used) % 3 == 0);
      assert(partition_into_triangles(e.used));
      assert(e.charge == pop(e.selection) - 2 * (pop(e.used) / 3));
      assert(!(e.used & rim & ~e.selection));
      for (auto tri : T)
        if (tri & (e.used | blocked))
          assert(tri & (e.selection | pre));
    }
  }
};
int main() {
  int a, b, z, m, n;
  while (std::cin >> a >> b >> z >> m >> n) {
    Local w(a, b, z, m);
    w.packs(0, 0, 0);
    w.verify();
    std::cout << a << ' ' << b << ' ' << z << ' ' << m << ' ' << n;
    for (auto &r : w.best)
      std::cout << ' ' << r.charge;
    std::cout << '\n';
  }
}
