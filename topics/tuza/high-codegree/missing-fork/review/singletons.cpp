// Construct witnesses via selected spokes followed by the forced base matching.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using std::array;
using std::string;
using std::vector;
using U = uint64_t;
struct Graph {
  int n;
  unsigned all;
  array<unsigned, 11> adj{};
  array<array<U, 11>, 11> lookup{};
  vector<std::pair<int, int>> edges;
  vector<U> triangles;
  explicit Graph(const string &input)
      : n(input.at(0) - 63), all((1u << n) - 1) {
    if (n > 11 || n < 6)
      throw std::runtime_error("order");
    int j = 0;
    for (int b = 1; b < n; b++)
      for (int a = 0; a < b; a++, j++)
        if ((input.at(1 + j / 6) - 63) & (1 << (5 - j % 6))) {
          adj[a] |= 1u << b;
          adj[b] |= 1u << a;
          lookup[a][b] = lookup[b][a] = U{1} << edges.size();
          edges.emplace_back(a, b);
        }
    for (auto [a, b] : edges)
      for (int c = b + 1; c < n; c++)
        if (lookup[a][c] && lookup[b][c])
          triangles.push_back(lookup[a][b] | lookup[a][c] | lookup[b][c]);
  }
};
struct Witness {
  U r, m;
  unsigned q;
};
struct Solve {
  const Graph &g;
  Witness witness{};
  bool matching(U &m, unsigned allowed, int need,
                const array<unsigned, 11> &adj) {
    if (need == 0)
      return true;
    if (std::popcount(allowed) < 2 * need)
      return false;
    int a = std::countr_zero(allowed);
    allowed ^= 1u << a;
    for (unsigned bs = allowed & adj[a]; bs; bs &= bs - 1) {
      int b = std::countr_zero(bs);
      if (matching(m, allowed ^ (1u << b), need - 1, adj)) {
        m |= g.lookup[a][b];
        return true;
      }
    }
    return matching(m, allowed, need, adj);
  }
  bool try_pack(U used, int size) {
    auto residual = g.adj;
    for (U es = used; es; es &= es - 1) {
      auto [a, b] = g.edges[std::countr_zero(es)];
      residual[a] ^= 1u << b;
      residual[b] ^= 1u << a;
    }
    for (unsigned q = 0; q <= g.all; q++) {
      int need = std::popcount(q) + size;
      if (2 * need > g.n)
        continue;
      unsigned rem = g.all ^ q, endpoints = 0;
      U m = 0;
      bool ok = true;
      for (unsigned vs = rem; vs; vs &= vs - 1) {
        int a = std::countr_zero(vs);
        unsigned f = residual[a] & rem;
        if (f & (f - 1)) {
          ok = false;
          break;
        }
        if (f) {
          int b = std::countr_zero(f);
          endpoints |= 1u << a;
          m |= g.lookup[a][b];
        }
      }
      if (!ok)
        continue;
      int rest = std::max(0, need - std::popcount(m));
      if (matching(m, g.all ^ endpoints, rest, residual)) {
        witness = {used, m, q};
        return true;
      }
    }
    return false;
  }
  bool find(U used, int next, int goal, int count) {
    if (count == goal)
      return try_pack(used, count);
    for (int j = next; j < int(g.triangles.size()); j++)
      if (!(used & g.triangles[j]) &&
          find(used | g.triangles[j], j + 1, goal, count + 1))
        return true;
    return false;
  }
};
int main() {
  string code;
  while (std::cin >> code) {
    Graph g(code);
    Solve s{g};
    bool ok = false;
    for (int k = 0; k <= g.n / 2 && !ok; k++)
      ok = s.find(0, 0, k, 0);
    if (!ok)
      throw std::runtime_error("no witness for " + code);
    auto [r, m, q] = s.witness;
    std::cout << code << " S " << r << ' ' << m << ' ' << q << '\n';
  }
}
