// Pair certificates and consistency at the three corners of every triangle.
// Input is the graph6 catalogue, one complete endpoint link component per line.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <tuple>
#include <vector>

using Mask = unsigned;
using Permutation = std::array<int, 4>;
constexpr int max_wedges = 4096;

struct Root {
  int type;
  int vertex;
  std::vector<int> common;
  std::vector<int> wedges;
  std::vector<Mask> link;
  bool independent = true;
  std::array<std::array<int, 16>, 4> costs{};
  std::set<std::pair<int, int>> zeros;
};

struct Glue {
  int left, right;
  Permutation map;
};
struct Matching {
  Mask vertices, edges;
  int size;
};

void side_prices(Root &root) {
  const auto &g = root.link;
  const int n = g.size(), k = root.common.size();
  for (int c : root.common)
    if (g[c] & g[root.vertex])
      root.independent = false;
  if (!root.independent)
    return; // Isomorphic interfaces remain allowed at such roots.
  std::vector<int> vertices;
  for (int i = 0; i < n; ++i)
    if (i != root.vertex && !(g[root.vertex] >> i & 1U))
      vertices.push_back(i);
  const int private_count = vertices.size();
  vertices.insert(vertices.end(), root.common.begin(), root.common.end());
  std::vector<Mask> edges;
  for (int i = 0; i < n - 1; ++i)
    for (int j = i + 1; j < n - 1; ++j)
      if (g[vertices[i]] >> vertices[j] & 1U)
        edges.push_back((1U << i) | (1U << j));
  std::vector<Matching> matches{{0, 0, 0}};
  for (int e = 0; e < (int)edges.size(); ++e) {
    auto end = matches.size();
    for (std::size_t j = 0; j < end; ++j) {
      auto m = matches[j];
      if (!(m.vertices & edges[e]))
        matches.push_back(
            {m.vertices | edges[e], m.edges | (1U << e), m.size + 1});
    }
  }
  Mask limit = 1U << (n - 1);
  std::vector<Mask> uncovered(limit);
  for (Mask q = 0; q < limit; ++q)
    for (int e = 0; e < (int)edges.size(); ++e)
      if (!(edges[e] & q))
        uncovered[q] |= 1U << e;
  std::array<Mask, 4> incident{};
  for (int c = 0; c < k; ++c)
    for (int e = 0; e < (int)edges.size(); ++e)
      if (edges[e] >> (private_count + c) & 1U)
        incident[c] |= 1U << e;
  for (auto &row : root.costs)
    row.fill(99);
  for (auto m : matches) {
    Mask required = 0;
    for (int e = 0; e < (int)edges.size(); ++e)
      if (!(m.edges >> e & 1U) && (edges[e] & m.vertices))
        required |= 1U << e;
    for (Mask q = 0; q < limit; ++q) {
      if (required & uncovered[q])
        continue;
      int delta = std::popcount(q) - m.size;
      int selected = q >> private_count;
      if (delta == 0 && m.size > 0)
        root.zeros.insert({(m.vertices & ~q) >> private_count, selected});
      for (int c = 0; c < k; ++c) {
        if (m.vertices >> (private_count + c) & 1U ||
            (incident[c] & uncovered[q]))
          continue;
        int &best = root.costs[c][selected];
        best = std::min(best, delta);
      }
    }
  }
}

bool certified(const Root &a, const Root &b, const Permutation &p) {
  if (!a.independent)
    return false;
  const int n = a.common.size(), full = (1 << n) - 1;
  std::array<int, 16> forward{};
  for (unsigned s = 1; s <= (unsigned)full; ++s)
    forward[s] = forward[s & (s - 1)] | (1 << p[std::countr_zero(s)]);
  for (auto [r, q] : a.zeros)
    for (auto [s, t] : b.zeros)
      if (!(forward[r] & ~t) && !(s & ~forward[q]))
        return true;
  for (int c = 0; c < n; ++c)
    for (int q = 0; q <= full; ++q)
      for (int t = 0; t <= full; ++t) {
        int total = a.costs[c][q] + b.costs[p[c]][t];
        if (total <= 1 || (total <= 2 && (forward[q] | t) == full))
          return true;
      }
  return false;
}

bool preserves_edges(const Root &a, const Root &b, const Permutation &p) {
  for (int i = 0; i < (int)a.common.size(); ++i)
    for (int j = 0; j < i; ++j)
      if (((a.link[a.common[i]] >> a.common[j]) & 1U) !=
          ((b.link[b.common[p[i]]] >> b.common[p[j]]) & 1U))
        return false;
  return true;
}

using NamedMap = std::tuple<std::string, int, std::string, int, Permutation>;

int main(int argc, char **argv) {
  // An optional incidence result lists the surviving nonempty degree-four maps.
  std::set<NamedMap> incidence;
  const bool restrict_maps = argc == 3 && std::string(argv[1]) == "--one-edge-maps";
  if (argc != 1 && !restrict_maps)
    return 1;
  if (restrict_maps) {
    std::ifstream file(argv[2]);
    if (!file) return 1;
    std::string a, b, word;
    int r, s;
    while (file >> a) {
      if (!(file >> r >> b >> s >> word) || word.size() != 4) return 1;
      Permutation p{}, inverse{};
      std::string sorted = word;
      std::sort(sorted.begin(), sorted.end());
      if (sorted != "0123") return 1;
      for (int i = 0; i < 4; ++i) {
        p[i] = word[i] - '0';
        inverse[p[i]] = i;
      }
      incidence.emplace(a, r, b, s, p);
      incidence.emplace(b, s, a, r, inverse);
    }
    if (incidence.empty() || !file.eof()) return 1;
  }
  std::vector<std::string> types;
  std::vector<Root> roots;
  std::vector<int> reverse;
  std::string g6;
  while (std::cin >> g6) {
    int n = g6[0] - 63;
    if (n < 3 || n > 11 ||
        g6.size() != 1 + std::size_t((n * (n - 1) / 2 + 5) / 6))
      return 1;
    std::vector<Mask> g(n);
    int bit = 0;
    for (int b = 1; b < n; ++b)
      for (int a = 0; a < b; ++a, ++bit)
        if ((g6[1 + bit / 6] - 63) >> (5 - bit % 6) & 1) {
          g[a] |= 1U << b;
          g[b] |= 1U << a;
        }
    int type = types.size();
    types.push_back(g6);
    std::array<std::array<int, 11>, 11> wedge{};
    for (int a = 0; a < n; ++a)
      for (int b = a + 1; b < n; ++b)
        if (g[a] >> b & 1U) {
          int w = reverse.size();
          wedge[a][b] = w;
          wedge[b][a] = w + 1;
          reverse.push_back(w + 1);
          reverse.push_back(w);
        }
    for (int v = 0; v < n; ++v) {
      Root root{};
      root.type = type;
      root.vertex = v;
      root.link = g;
      for (int w = 0; w < n; ++w)
        if (g[v] >> w & 1U) {
          root.common.push_back(w);
          root.wedges.push_back(wedge[v][w]);
        }
      if (root.common.size() < 2 || root.common.size() > 4)
        return 1;
      side_prices(root);
      roots.push_back(root);
    }
  }
  const int nw = reverse.size();
  if (nw > max_wedges || roots.empty())
    return 1;
  std::vector<Glue> glues;
  for (int i = 0; i < (int)roots.size(); ++i)
    for (int j = i; j < (int)roots.size(); ++j) {
      const Root &a = roots[i], &b = roots[j];
      int n = a.common.size();
      if (n != (int)b.common.size())
        continue;
      Permutation p = {0, 1, 2, 3};
      do {
        if (restrict_maps && n == 4 && !a.independent &&
            !incidence.contains({types[a.type], a.vertex, types[b.type], b.vertex, p}))
          continue;
        if (preserves_edges(a, b, p) && !certified(a, b, p))
          glues.push_back({i, j, p});
      } while (std::next_permutation(p.begin(), p.begin() + n));
    }
  std::vector<bool> live(types.size(), true);
  std::cerr << "Allowed maps before triangle consistency " << glues.size()
            << '\n';
  while (true) {
    using Row = std::bitset<max_wedges>;
    std::vector<Row> opposite(nw), flipped(nw), compatible(nw);
    std::vector<bool> seen(roots.size(), false);
    for (const auto &m : glues) {
      seen[m.left] = seen[m.right] = true;
      const auto &a = roots[m.left], &b = roots[m.right];
      for (int i = 0; i < (int)a.common.size(); ++i) {
        int w = a.wedges[i], v = b.wedges[m.map[i]];
        opposite[w].set(v);
        opposite[v].set(w);
        flipped[w].set(reverse[v]);
        flipped[v].set(reverse[w]);
      }
    }
    for (int i = 0; i < (int)roots.size(); ++i)
      if (!seen[i])
        live[roots[i].type] = false;
    for (int w = 0; w < nw; ++w)
      for (int v = w; v < nw; ++v)
        if (opposite[w][v] &&
            (opposite[reverse[w]] & flipped[reverse[v]]).any()) {
          compatible[w].set(v);
          compatible[v].set(w);
        }
    auto before = glues.size();
    std::erase_if(glues, [&](const Glue &m) {
      const auto &a = roots[m.left], &b = roots[m.right];
      if (!live[a.type] || !live[b.type])
        return true;
      for (int i = 0; i < (int)a.common.size(); ++i)
        if (!compatible[a.wedges[i]][b.wedges[m.map[i]]])
          return true;
      return false;
    });
    std::cerr << "After consistency " << glues.size() << " maps, "
              << std::count(live.begin(), live.end(), true) << " types\n";
    if (before == glues.size())
      break;
  }
  for (const auto &m : glues) {
    const auto &a = roots[m.left], &b = roots[m.right];
    std::cout << types[a.type] << ' ' << a.vertex << ' ' << types[b.type] << ' '
              << b.vertex;
    for (int i = 0; i < (int)a.common.size(); ++i)
      std::cout << ' ' << m.map[i];
    std::cout << '\n';
  }
}
