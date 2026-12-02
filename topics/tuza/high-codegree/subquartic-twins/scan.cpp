// Stream ten-vertex graph6 records. Test the residual two-matching criterion.
// The retained failure lines go to stdout, counts to stderr.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Mask = unsigned;
struct Graph {
  std::array<Mask, 10> adjacent{};
  explicit Graph(const std::string &record) {
    if (record.size() != 9 || record[0] != 'I')
      throw std::invalid_argument("expected short graph6 of order ten");
    int bit = 0;
    for (int b = 1; b < 10; ++b)
      for (int a = 0; a < b; ++a, ++bit)
        if ((record[1 + bit / 6] - 63) >> (5 - bit % 6) & 1) {
          adjacent[a] |= 1U << b;
          adjacent[b] |= 1U << a;
        }
  }
  int edges(Mask vertices) const {
    int total = 0;
    for (int a = 0; a < 10; ++a)
      if (vertices >> a & 1)
        total += std::popcount(adjacent[a] & vertices);
    return total / 2;
  }
  bool lemma46() const {
    for (int z = 0; z < 10; ++z) {
      bool good = true;
      for (int a = 0; a < 10; ++a)
        if (a != z && std::popcount(adjacent[a] & ~(1U << z)) > 2)
          good = false;
      if (good)
        return true;
    }
    return false;
  }
};
struct TwoMatchings {
  const Graph &graph;
  Mask vertices;
  int target;
  std::array<Mask, 10> first{};
  std::array<Mask, 10> answer_first{}, answer_second{};
  std::array<int, 1024> memo;
  bool found = false;
  explicit TwoMatchings(const Graph &g, Mask v, int t)
      : graph(g), vertices(v), target(t) {}
  int second(Mask available) {
    int &answer = memo[available];
    if (answer >= 0)
      return answer;
    int a = std::countr_zero(available);
    Mask rest = available & (available - 1);
    answer = second(rest);
    for (Mask choices = graph.adjacent[a] & rest & ~first[a]; choices;
         choices &= choices - 1) {
      Mask b = choices & -choices;
      answer = std::max(answer, 1 + second(rest ^ b));
    }
    return answer;
  }
  void enumerate(Mask available, int size) {
    if (found || size + std::popcount(available) / 2 + std::popcount(vertices) / 2 < target)
      return;
    if (!available) {
      memo.fill(-1);
      memo[0] = 0;
      found = size + second(vertices) >= target;
      if (found) {
        answer_first = first;
        Mask rest = vertices;
        while (rest) {
          int a = std::countr_zero(rest);
          Mask after = rest & (rest - 1);
          bool paired = false;
          for (Mask choices = graph.adjacent[a] & after & ~first[a]; choices;
               choices &= choices - 1) {
            Mask b = choices & -choices;
            if (second(rest) == 1 + second(after ^ b)) {
              int j = std::countr_zero(b);
              answer_second[a] = b;
              answer_second[j] = 1U << a;
              rest = after ^ b;
              paired = true;
              break;
            }
          }
          if (!paired)
            rest = after;
        }
      }
      return;
    }
    int a = std::countr_zero(available);
    Mask rest = available & (available - 1);
    for (Mask choices = graph.adjacent[a] & rest; choices; choices &= choices - 1) {
      Mask b = choices & -choices;
      int j = std::countr_zero(b);
      first[a] = b;
      first[j] = 1U << a;
      enumerate(rest ^ b, size + 1);
      first[a] = first[j] = 0;
      if (found)
        return;
    }
    enumerate(rest, size);
  }
  bool exists() {
    if (target > 2 * (std::popcount(vertices) / 2))
      return false;
    enumerate(vertices, 0);
    return found;
  }
};
std::uint64_t encode_matching(const std::array<Mask, 10> &matching) {
  std::uint64_t result = 0;
  int bit = 0;
  for (int b = 1; b < 10; ++b)
    for (int a = 0; a < b; ++a, ++bit)
      if (matching[a] >> b & 1)
        result |= std::uint64_t{1} << bit;
  return result;
}
int main(int argc, char **argv) {
  if (argc != 1 && argc != 2)
    throw std::invalid_argument("usage: scan [witnesses.tsv]");
  std::ofstream witnesses;
  if (argc == 2) {
    witnesses.open(argv[1]);
    if (!witnesses)
      throw std::invalid_argument("could not open witness output");
  }
  long count = 0, old = 0, new_criterion = 0, failure = 0;
  std::array<long, 4> by_size{};
  std::string record;
  while (std::cin >> record) {
    Graph graph(record);
    ++count;
    bool is_old = graph.lemma46();
    if (is_old)
      ++old;
    if (!graph.edges(1023)) {
      if (witnesses)
        witnesses << record << "\t0\t0\t0\n";
      continue;
    }
    bool success = false;
    for (int size = 1; size <= 3 && !success; ++size)
      for (Mask z = 1; z < 1024 && !success; ++z) {
        if (std::popcount(z) != size)
          continue;
        Mask remaining = 1023 ^ z;
        int edges = graph.edges(remaining);
        int target = (edges + 2 * size) / 2;
        if (edges < target)
          continue;
        TwoMatchings pair(graph, remaining, target);
        if (pair.exists()) {
          new_criterion += !is_old;
          by_size[size] += !is_old;
          if (witnesses)
            witnesses << record << '\t' << z << '\t'
                      << encode_matching(pair.answer_first) << '\t'
                      << encode_matching(pair.answer_second) << '\n';
          success = true;
        }
      }
    if (!success) {
      ++failure;
      std::cout << record << '\n';
    }
  }
  std::cerr << "graphs " << count << " lemma46 " << old << " additional "
            << new_criterion << " failures " << failure << '\n';
  for (int k = 1; k <= 3; ++k)
    std::cerr << "first_Z_size " << k << ' ' << by_size[k] << '\n';
}
