// Test every graph on seven labelled vertices under the local hypotheses
// used in the structural proof. Isolated vertices are permitted.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using Mask = unsigned;
constexpr int n = 7, slots = n * (n - 1) / 2;
struct Face {
  Mask e, v;
};
Mask ix[n][n]{};
std::array<Mask, slots> endpoints;
std::vector<Face> all;
std::array<Mask, 35> tetra_edges{};
int pc(Mask m) { return std::popcount(m); }
int low(Mask m) { return std::countr_zero(m); }
void need(bool condition) {
  if (!condition)
    throw std::runtime_error("counterexample");
}
unsigned long long checked_graphs = 0, families = 0, closed = 0,
                   nonempty_graphs = 0;
int main() {
  int k = 0;
  for (int a = 0; a < n; a++)
    for (int b = a + 1; b < n; b++) {
      ix[a][b] = ix[b][a] = 1u << k;
      endpoints[k++] = (1u << a) | (1u << b);
    }
  for (Mask s = 0; s < (1u << n); s++)
    if (pc(s) == 3 || pc(s) == 4) {
      Mask e = 0;
      for (int j = 0; j < slots; j++)
        if ((s & endpoints[j]) == endpoints[j])
          e |= 1u << j;
      if (pc(s) == 3)
        all.push_back({e, s});
      else {
        static int tetra = 0;
        tetra_edges[tetra++] = e;
      }
    }
  for (Mask g = 0; g < (1u << slots); g++) {
    std::array<Mask, n> adj{};
    std::array<int, slots> pages{};
    bool ok = true;
    for (Mask a = g; a; a &= a - 1) {
      Mask e = endpoints[low(a)];
      int x = low(e), y = low(e & (e - 1));
      adj[x] |= 1u << y;
      adj[y] |= 1u << x;
    }
    for (Mask v : adj)
      if (pc(v) > 5)
        ok = false;
    for (Mask a = g; a && ok; a &= a - 1) {
      int j = low(a);
      Mask e = endpoints[j];
      int x = low(e), y = low(e & (e - 1));
      pages[j] = pc(adj[x] & adj[y]);
      if (pages[j] > 2)
        ok = false;
    }
    if (!ok)
      continue;
    for (int v = 0; v < n && ok; v++) {
      Mask rest = adj[v];
      while (rest) {
        Mask part = rest & -rest;
        for (Mask a = part; a;) {
          int j = low(a);
          a &= a - 1;
          Mask new_nodes = adj[j] & adj[v] & ~part;
          part |= new_nodes;
          a |= new_nodes;
        }
        rest &= ~part;
        if (pc(part) < 4)
          continue;
        bool cycle = true;
        int doubled = 0;
        for (Mask a = part; a; a &= a - 1) {
          int i = low(a);
          Mask others = adj[i] & part;
          if (pc(others) != 2)
            cycle = false;
          for (Mask b = others; b; b &= b - 1) {
            int j = low(b);
            if (i < j && pages[low(ix[i][j])] == 2)
              ++doubled;
          }
        }
        if ((cycle && doubled > pc(part) - 2) ||
            (!cycle && pc(part) == 5 && doubled == 4)) {
          ok = false;
          break;
        }
      }
    }
    if (!ok)
      continue;
    checked_graphs++;
    std::vector<Face> f;
    for (auto face : all)
      if (!(face.e & ~g))
        f.push_back(face);
    if (!f.empty())
      nonempty_graphs++;
    Mask full = (1u << f.size()) - 1, remaining = full;
    std::vector<Mask> tets;
    for (Mask t : tetra_edges)
      if (!(t & ~g)) {
        Mask faces = 0;
        for (size_t i = 0; i < f.size(); i++)
          if (!(f[i].e & ~t))
            faces |= 1u << i;
        need(pc(faces) == 4);
        tets.push_back(faces);
        remaining &= ~(faces & -faces);
      }
    closed += tets.size();
    // Simulate the elementary collapses, including erasing the free edge.
    Mask kept_graph = g;
    while (remaining) {
      Mask singles = 0;
      for (Mask a = remaining; a; a &= a - 1)
        singles ^= f[low(a)].e;
      need(singles != 0);
      Mask which = singles & -singles;
      bool used = false;
      for (Mask a = remaining; a; a &= a - 1)
        if (f[low(a)].e & which) {
          need(!used);
          remaining &= ~(a & -a);
          used = true;
        }
      kept_graph &= ~which;
    }
    need(pc(kept_graph) == pc(g) - int(f.size()) + int(tets.size()));
    auto components = [](Mask edges) {
      int count = 0;
      Mask todo = (1u << n) - 1;
      while (todo) {
        Mask comp = todo & -todo, prev;
        do {
          prev = comp;
          for (Mask e = edges; e; e &= e - 1)
            if (endpoints[low(e)] & comp)
              comp |= endpoints[low(e)];
        } while (comp != prev);
        todo &= ~comp;
        ++count;
      }
      return count;
    };
    int c = components(g);
    need(c == components(kept_graph));
    need(int(f.size()) - int(tets.size()) <= pc(g) - n + c);
    for (Mask subset = full; subset; subset = (subset - 1) & full) {
      bool contains_tet = false;
      for (auto t : tets)
        if ((subset & t) == t) {
          contains_tet = true;
          break;
        }
      if (contains_tet)
        continue;
      Mask odd = 0, vertices = 0;
      for (Mask a = subset; a; a &= a - 1) {
        auto face = f[low(a)];
        odd ^= face.e;
        vertices |= face.v;
      }
      int boundary = pc(odd);
      need(3 * boundary >= 2 * pc(vertices));
      need(11 * boundary >= 6 * pc(subset));
      families++;
    }
  }
  std::cout << checked_graphs << " graphs; " << nonempty_graphs
            << " with triangles; " << closed << " tetrahedra; " << families
            << " triangle families checked\n";
}
