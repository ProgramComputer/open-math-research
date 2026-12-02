// Matching-first full-component transfer costs, with private/contact triangles.
// Input: graph6 root. argv[1] is 1 or 2, the number of disjoint common rim
// edges. Output: graph6 root followed by 256 boundary costs. A runtime check
// verifies the catalogue fact that no private vertex contacts both ends of a
// rim edge.
#include "link.hpp"

namespace {
using namespace incidence;
struct Matching {
  VertexMask vertices;
  EdgeMask edges;
  int size;
};

std::array<int, 256> profile(const Graph &link, int root, int shape) {
  std::vector<int> common, private_vertices;
  for (int v = 0; v < link.order; ++v)
    if (v != root)
      ((link.neighbors[root] >> v & 1U) ? common : private_vertices)
          .push_back(v);
  if (common.size() != 4)
    throw std::invalid_argument("expected a degree-four root");
  std::vector<Edge> rim;
  for (int a : common)
    for (int b : common)
      if (a < b && (link.neighbors[a] >> b & 1U))
        rim.emplace_back(a, b);
  if (static_cast<int>(rim.size()) != shape)
    throw std::invalid_argument("wrong common-neighbor shape");
  std::vector<int> ordered;
  for (auto [a, b] : rim) {
    ordered.push_back(a);
    ordered.push_back(b);
    for (int v : private_vertices)
      if ((link.neighbors[a] >> v & 1U) && (link.neighbors[b] >> v & 1U))
        throw std::runtime_error("catalogue has a shared-rim contact");
  }
  if (std::set<int>(ordered.begin(), ordered.end()).size() != ordered.size())
    throw std::invalid_argument("the common rim is not a matching");
  for (int v : common)
    if (std::find(ordered.begin(), ordered.end(), v) == ordered.end())
      ordered.push_back(v);

  const int private_order = private_vertices.size();
  std::vector<int> vertices = private_vertices;
  vertices.insert(vertices.end(), ordered.begin(), ordered.end());
  const int order = vertices.size();
  std::vector<Edge> edges;
  for (int a = 0; a < private_order; ++a)
    for (int b = a + 1; b < order; ++b)
      if (link.neighbors[vertices[a]] >> vertices[b] & 1U)
        edges.emplace_back(a, b);

  std::vector<EdgeMask> packed{0};
  std::set<EdgeMask> seen{0};
  for (int a = 0; a < order; ++a)
    for (int b = a + 1; b < order; ++b)
      for (int c = b + 1; c < order; ++c) {
        EdgeMask triangle = 0;
        for (int j = 0; j < static_cast<int>(edges.size()); ++j)
          if (edges[j] == Edge(a, b) || edges[j] == Edge(a, c) ||
              edges[j] == Edge(b, c))
            triangle |= EdgeMask{1} << j;
        if (std::popcount(triangle) != 3)
          continue;
        const std::size_t previous = packed.size();
        for (std::size_t i = 0; i < previous; ++i)
          if (!(packed[i] & triangle) &&
              seen.insert(packed[i] | triangle).second)
            packed.push_back(packed[i] | triangle);
      }

  std::array<int, 256> raw;
  raw.fill(99);
  for (EdgeMask triangles : packed) {
    std::vector<Matching> matchings{{0, 0, 0}};
    for (int j = 0; j < static_cast<int>(edges.size()); ++j)
      if (!(triangles >> j & 1U)) {
        auto [a, b] = edges[j];
        VertexMask occupied = (VertexMask{1} << a) | (VertexMask{1} << b);
        const std::size_t previous = matchings.size();
        for (std::size_t i = 0; i < previous; ++i)
          if (!(matchings[i].vertices & occupied))
            matchings.push_back({matchings[i].vertices | occupied,
                                 matchings[i].edges | (EdgeMask{1} << j),
                                 matchings[i].size + 1});
      }
    for (auto matching : matchings)
      for (VertexMask q = 0; q < (VertexMask{1} << private_order); ++q) {
        int required_common = 0;
        bool valid = true;
        for (int j = 0; j < static_cast<int>(edges.size()); ++j) {
          if ((triangles | matching.edges) >> j & 1U)
            continue;
          auto [a, b] = edges[j];
          if (q >> a & 1U)
            continue;
          if (b < private_order) {
            if (!(q >> b & 1U)) {
              valid = false;
              break;
            }
          } else
            required_common |= 1 << (b - private_order);
        }
        if (!valid)
          continue;
        int spent_common = matching.vertices >> private_order;
        int state = 16 * spent_common + required_common;
        int cost =
            std::popcount(triangles) / 3 + std::popcount(q) - matching.size;
        raw[state] = std::min(raw[state], cost);
      }
  }
  // The used side contacts and required core cover are allowed to be subsets
  // of the supplied free-spoke and selected-spoke sets, respectively.
  for (int bit = 1; bit < 256; bit <<= 1)
    for (int state = 0; state < 256; ++state)
      if (state & bit)
        raw[state] = std::min(raw[state], raw[state ^ bit]);
  std::array<int, 256> result;
  for (int state = 0; state < 256; ++state)
    result[state] = raw[state ^ 240]; // Complement the four core-spent bits.
  return result;
}
} // namespace

int main(int argc, char **argv) {
  if (argc != 2 ||
      (std::string(argv[1]) != "1" && std::string(argv[1]) != "2")) {
    std::cerr << "usage: full-side-profiles {1|2}\n";
    return 1;
  }
  const int shape = std::stoi(argv[1]);
  std::string record;
  int root;
  try {
    while (std::cin >> record >> root) {
      auto graph = incidence::Graph::from_graph6(record);
      if (root < 0 || root >= graph.order)
        throw std::invalid_argument("invalid root");
      auto costs = profile(graph, root, shape);
      std::cout << record << ' ' << root;
      for (int cost : costs)
        std::cout << ' ' << cost;
      std::cout << '\n';
    }
  } catch (const std::exception &error) {
    std::cerr << "full-side-profiles: " << error.what() << '\n';
    return 1;
  }
}
