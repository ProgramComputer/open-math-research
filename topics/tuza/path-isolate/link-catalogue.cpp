// Produce the connected P3-plus-isolate link catalogue.
//
// Input: short graph6 records from geng -c -d2 -D4, orders 5 through 11.
// Output: retained graph6 records, one per line. Counts go to stderr.
//
// This is a FULL-component singleton test. It does not use the stronger
// partial-spoke/isolated-component test from the exploratory edge-star code.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr int max_order = 11;
using VertexMask = std::uint32_t;
using EdgeMask = std::uint32_t;
using Edge = std::pair<int, int>;

struct Graph {
  int order;
  std::array<VertexMask, max_order> neighbors{};

  VertexMask vertices() const { return (VertexMask{1} << order) - 1; }

  static Graph from_graph6(const std::string &record) {
    if (record.empty())
      throw std::invalid_argument("empty graph6 record");
    int order = static_cast<unsigned char>(record[0]) - 63;
    if (order < 3 || order > max_order)
      throw std::invalid_argument("expected graph order between 3 and 11");
    int edge_bits = order * (order - 1) / 2;
    if (record.size() != 1 + static_cast<std::size_t>((edge_bits + 5) / 6))
      throw std::invalid_argument("wrong short graph6 record length");
    for (unsigned char c : record)
      if (c < 63 || c > 126)
        throw std::invalid_argument("invalid graph6 character");

    Graph graph{order};
    int bit = 0;
    for (int b = 1; b < order; ++b)
      for (int a = 0; a < b; ++a, ++bit)
        if ((record[1 + bit / 6] - 63) >> (5 - bit % 6) & 1) {
          graph.neighbors[a] |= VertexMask{1} << b;
          graph.neighbors[b] |= VertexMask{1} << a;
        }

    for (int a = 0; a < order; ++a) {
      int degree = std::popcount(graph.neighbors[a]);
      if (degree < 2 || degree > 4)
        throw std::invalid_argument(
            "expected minimum degree 2 and maximum degree 4");
    }
    VertexMask reached = 1;
    while (true) {
      VertexMask next = reached;
      for (int a = 0; a < order; ++a)
        if (reached >> a & 1U)
          next |= graph.neighbors[a];
      if (next == reached)
        break;
      reached = next;
    }
    if (reached != graph.vertices())
      throw std::invalid_argument("expected a connected graph");
    return graph;
  }

  int induced_edges(VertexMask set) const {
    int degree_sum = 0;
    for (int a = 0; a < order; ++a)
      if (set >> a & 1U)
        degree_sum += std::popcount(neighbors[a] & set);
    return degree_sum / 2;
  }

  int path_isolate_roots() const {
    int count = 0;
    for (int root = 0; root < order; ++root) {
      VertexMask common = neighbors[root];
      if (std::popcount(common) != 4 || induced_edges(common) != 2)
        continue;
      // Two edges on four vertices form P3+K1 precisely when they meet.
      for (int a = 0; a < order; ++a)
        if ((common >> a & 1U) && std::popcount(neighbors[a] & common) == 2) {
          ++count;
          break;
        }
    }
    return count;
  }

  bool admissible_cone() const {
    // The cone spoke at a has neighbors[a] as its exact common neighborhood.
    for (int a = 0; a < order; ++a)
      if (std::popcount(neighbors[a]) == 4 && induced_edges(neighbors[a]) > 2)
        return false;
    // For a link edge ab, the cone endpoint is an additional common neighbor.
    // Three common link vertices already exhibit a codegree-four cone edge
    // with three induced star edges, excluded by the reviewed <=2 condition.
    // More than three would violate maximum triangle codegree four itself.
    for (int a = 0; a < order; ++a)
      for (int b = a + 1; b < order; ++b)
        if ((neighbors[a] >> b & 1U) &&
            std::popcount(neighbors[a] & neighbors[b]) >= 3)
          return false;
    return true;
  }

  std::vector<Edge> edges() const {
    std::vector<Edge> result;
    for (int a = 0; a < order; ++a)
      for (int b = a + 1; b < order; ++b)
        if (neighbors[a] >> b & 1U)
          result.emplace_back(a, b);
    return result;
  }
};

class MatchingOracle {
public:
  explicit MatchingOracle(const Graph &graph) : graph_(graph) {
    memo_.fill(-1);
    memo_[0] = 0;
  }

  int maximum(VertexMask available) {
    int &answer = memo_[available];
    if (answer >= 0)
      return answer;
    int a = std::countr_zero(available);
    VertexMask rest = available & (available - 1);
    answer = maximum(rest); // a is unmatched.
    for (VertexMask choices = graph_.neighbors[a] & rest; choices;
         choices &= choices - 1) {
      VertexMask b = choices & -choices;
      answer = std::max(answer, 1 + maximum(rest ^ b));
    }
    return answer;
  }

private:
  const Graph &graph_;
  std::array<int, VertexMask{1} << max_order> memo_;
};

bool full_component_reduction(const Graph &graph, int packed_link_triangles) {
  MatchingOracle matching(graph);
  VertexMask full = graph.vertices();
  int maximum = matching.maximum(full);
  for (VertexMask q = 0; q <= full; ++q) {
    int required = std::popcount(q) + packed_link_triangles;
    if (required > maximum)
      continue;
    VertexMask remaining = full ^ q;
    VertexMask forced_endpoints = 0;
    bool forced_edges_are_matching = true;
    for (VertexMask todo = remaining; todo; todo &= todo - 1) {
      int a = std::countr_zero(todo);
      VertexMask adjacent = graph.neighbors[a] & remaining;
      if (std::popcount(adjacent) > 1) {
        forced_edges_are_matching = false;
        break;
      }
      if (adjacent)
        forced_endpoints |= VertexMask{1} << a;
    }
    if (!forced_edges_are_matching)
      continue;
    // All edges of graph-Q are forced into M. Extend that matching using
    // all other vertices, including Q and the isolated residual vertices.
    int size = std::popcount(forced_endpoints) / 2 +
               matching.maximum(full ^ forced_endpoints);
    if (size >= required)
      return true;
  }
  return false;
}

bool augmented_full_component_reduction(const Graph &original) {
  const auto edges =
      original.edges(); // At most 22 for a subquartic 11-vertex graph.
  std::array<std::array<int, max_order>, max_order> edge_index{};
  for (auto &row : edge_index)
    row.fill(-1);
  for (int i = 0; i < static_cast<int>(edges.size()); ++i) {
    auto [a, b] = edges[i];
    edge_index[a][b] = edge_index[b][a] = i;
  }
  std::vector<EdgeMask> triangles;
  for (int a = 0; a < original.order; ++a)
    for (int b = a + 1; b < original.order; ++b)
      for (int c = b + 1; c < original.order; ++c)
        if (edge_index[a][b] >= 0 && edge_index[a][c] >= 0 &&
            edge_index[b][c] >= 0)
          triangles.push_back((EdgeMask{1} << edge_index[a][b]) |
                              (EdgeMask{1} << edge_index[a][c]) |
                              (EdgeMask{1} << edge_index[b][c]));

  std::vector<EdgeMask> packings{0};
  std::set<EdgeMask> seen{0};
  for (EdgeMask triangle : triangles) {
    const std::size_t previous = packings.size();
    for (std::size_t i = 0; i < previous; ++i) {
      if (packings[i] & triangle)
        continue;
      EdgeMask used = packings[i] | triangle;
      if (!seen.insert(used).second)
        continue;
      packings.push_back(used);

      Graph remainder = original;
      for (int j = 0; j < static_cast<int>(edges.size()); ++j)
        if (used >> j & 1U) {
          auto [a, b] = edges[j];
          remainder.neighbors[a] ^= VertexMask{1} << b;
          remainder.neighbors[b] ^= VertexMask{1} << a;
        }
      if (full_component_reduction(remainder, std::popcount(used) / 3))
        return true;
    }
  }
  return false;
}

struct Counts {
  std::uint64_t input = 0, relevant = 0, cone = 0, ordinary = 0, augmented = 0;
  std::uint64_t retained = 0, rooted_sides = 0;
};
} // namespace

int main(int argc, char **argv) {
  const bool independent = argc == 2 && std::string(argv[1]) == "--independent";
  if (argc != 1 && !independent)
    return 1;
  std::array<Counts, max_order + 1> counts{};
  std::string record;
  std::uint64_t line = 0;
  try {
    while (std::getline(std::cin, record)) {
      ++line;
      if (!record.empty() && record.back() == '\r')
        record.pop_back();
      if (record.empty() || record == ">>graph6<<")
        continue;
      Graph graph = Graph::from_graph6(record);
      Counts &count = counts[graph.order];
      ++count.input;
      int roots = 0;
      if (independent) {
        bool valid = true;
        for (int v = 0; v < graph.order; ++v) {
          auto common = graph.neighbors[v];
          if (std::popcount(common) == 4) {
            ++roots;
            if (graph.induced_edges(common))
              valid = false;
          }
        }
        if (!valid)
          continue;
      } else {
        if (graph.order < 5)
          throw std::invalid_argument("path root requires order at least five");
        roots = graph.path_isolate_roots();
        if (!roots)
          continue;
      }
      ++count.relevant;
      if (!graph.admissible_cone())
        continue;
      ++count.cone;
      if (full_component_reduction(graph, 0)) {
        ++count.ordinary;
        continue;
      }
      if (augmented_full_component_reduction(graph)) {
        ++count.augmented;
        continue;
      }
      ++count.retained;
      count.rooted_sides += roots;
      std::cout << record << '\n';
    }
    if (std::cin.bad())
      throw std::runtime_error("input read failed");
  } catch (const std::exception &error) {
    std::cerr << "link-catalogue: line " << line << ": " << error.what()
              << '\n';
    return 1;
  }
  std::cerr
      << "order input relevant cone ordinary augmented retained rooted-sides\n";
  for (int n = independent ? 3 : 5; n <= max_order; ++n) {
    const auto &c = counts[n];
    if (c.input)
      std::cerr << n << ' ' << c.input << ' ' << c.relevant << ' ' << c.cone
                << ' ' << c.ordinary << ' ' << c.augmented << ' ' << c.retained
                << ' ' << c.rooted_sides << '\n';
  }
  return 0;
}
