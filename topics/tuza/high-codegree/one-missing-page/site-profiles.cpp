// Exact single-center costs. The input mask uses the lexicographic order on
// pairs of six exterior positions. The first k positions are the labelled pages.
#include "../../book-four-eleven/incidence/link.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <set>
#include <string>
#include <utility>
#include <vector>

using Mask = unsigned;
struct Geometry {
  std::array<Mask, 15> ends{};
  std::array<Mask, 64> incident{};
  std::vector<Mask> triangles;
  std::array<std::pair<int,int>,15> pairs{};
  Geometry() {
    int count = 0;
    Mask bit[6][6]{};
    for (int a=0; a<6; ++a) for (int b=a+1; b<6; ++b) {
      pairs[count] = {a,b};
      ends[count] = (1U<<a) | (1U<<b);
      bit[a][b] = 1U << count++;
    }
    for (int a=0; a<6; ++a) for (int b=a+1; b<6; ++b)
      for (int c=b+1; c<6; ++c)
        triangles.push_back(bit[a][b] | bit[a][c] | bit[b][c]);
    for (Mask q=0; q<64; ++q) for (int e=0; e<15; ++e)
      if (q & ends[e]) incident[q] |= 1U << e;
  }
};

int singleton(const Geometry &geometry, Mask site, const std::vector<int> &core_contacts) {
  incidence::Graph link{};
  std::array<int, 6> exterior{};
  link.order = 5;
  const int shared = core_contacts.size();
  for (int a=0; a<6; ++a)
    if (a < shared || (site & geometry.incident[1U << a])) exterior[a] = link.order++;
  auto join = [&](int a, int b) {
    link.neighbors[a] |= 1U << b;
    link.neighbors[b] |= 1U << a;
  };
  for (int a=0; a<5; ++a)
    for (int b=a+1; b<5; ++b) join(a,b);
  // Distinct shared exterior vertices see disjoint sets of the other centers.
  int next_center = 0;
  for (int a=0; a<shared; ++a)
    for (int j=0; j<core_contacts[a]; ++j) join(next_center++,exterior[a]);
  for (int e=0; e<15; ++e) if (site >> e & 1U) {
    auto [a,b] = geometry.pairs[e];
    join(exterior[a],exterior[b]);
  }
  if (link.edges().size() >= 32)
    throw std::runtime_error("link exceeds the singleton checker's edge mask");
  if (incidence::full_component_reduction(link,0)) return 1;
  if (incidence::augmented_full_component_reduction(link)) return 2;
  return 0;
}

std::vector<int> prices(const Geometry &geometry, Mask graph, int k) {
  const unsigned limit = 1U << k, pages = limit-1;
  std::vector<int> table(limit*limit, 99);
  std::vector<Mask> packings{0};
  std::set<Mask> seen{0};
  for (Mask t : geometry.triangles) if ((graph & t) == t) {
    std::size_t end = packings.size();
    for (std::size_t i=0; i<end; ++i) {
      Mask used = packings[i];
      if (!(used & t) && seen.insert(used | t).second)
        packings.push_back(used | t);
    }
  }
  for (Mask used : packings) {
    // Each pair stores the vertices and edges of a matching disjoint from used.
    std::vector<std::pair<Mask,Mask>> matchings{{0,0}};
    for (int e=0; e<15; ++e) if ((graph ^ used) >> e & 1U) {
      std::size_t end = matchings.size();
      for (std::size_t i=0; i<end; ++i) {
        auto [v,m] = matchings[i];
        if (!(v & geometry.ends[e]))
          matchings.emplace_back(v | geometry.ends[e], m | (1U << e));
      }
    }
    for (auto [v,m] : matchings) for (Mask q=0; q<64; ++q) {
      if ((graph ^ used ^ m) & ~geometry.incident[q]) continue;
      int cost = std::popcount(q) + std::popcount(used)/3 - std::popcount(m);
      auto &best = table[(v & pages)*limit+(q & pages)];
      best = std::min(best,cost);
    }
  }
  // Actual used page spokes must be a subset of those available.
  // Actual selected page spokes must include those required by the core.
  for (unsigned bit=1; bit<limit; bit*=2)
    for (unsigned f=0; f<limit; ++f) for (unsigned q=0; q<limit; ++q) {
      auto &best = table[f*limit+q];
      if (f & bit) best = std::min(best,table[(f^bit)*limit+q]);
      if (!(q & bit)) best = std::min(best,table[f*limit+(q^bit)]);
    }
  return table;
}

int main(int argc, char **argv) {
  const bool general = argc == 2 && std::string(argv[1]) == "--clique-sites";
  if (argc != 1 && !general) return 1;
  Geometry geometry;
  unsigned site;
  int k;
  while (std::cin >> site >> k) {
    if (site >= (1U << 15) || k<0 || k>5 || (!general && k!=4 && k!=5)) return 1;
    std::vector<int> contacts(k,1);
    if (general) {
      int count = 0;
      for (int &v : contacts) {
        if (!(std::cin >> v) || v<1 || v>5) return 1;
        count += v;
      }
      if (count > 5) return 1;
    }
    int removal = (general || k==5) ? singleton(geometry,site,contacts) : 0;
    std::cout << site << ' ' << k << ' ' << removal;
    if (removal==0) for (int cost : prices(geometry,site,k)) std::cout << ' ' << cost;
    std::cout << '\n';
  }
}
