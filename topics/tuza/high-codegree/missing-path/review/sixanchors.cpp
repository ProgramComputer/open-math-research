// For each admissible pivot link, find a literal extension of an old
// certificate.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using Mask = unsigned;
struct Old {
  Mask busy, selected;
  int deficit;
};
struct Match {
  Mask edges, ends;
};
struct Problem {
  int k;
  std::vector<std::pair<int, int>> ends;
  std::vector<Match> possible;
  std::array<std::array<Mask, 8>, 64> uncovered{};
  Problem(int n) : k(n) {
    for (int j = 0; j < k; j++)
      for (int a = 0; a < 6; a++)
        ends.emplace_back(a, 6 + j);
    for (int a = 6; a < 6 + k; a++)
      for (int b = a + 1; b < 6 + k; b++)
        ends.emplace_back(a, b);
    possible.emplace_back(0, 0);
    for (unsigned i = 0; i < ends.size(); i++) {
      auto [a, b] = ends[i];
      Mask vertices = (1u << a) | (1u << b);
      size_t before = possible.size();
      for (size_t j = 0; j < before; j++)
        if (!(vertices & possible[j].ends))
          possible.push_back(
              {possible[j].edges | (1u << i), possible[j].ends | vertices});
    }
    std::sort(possible.begin(), possible.end(), [](Match a, Match b) {
      return std::popcount(a.edges) > std::popcount(b.edges);
    });
    for (unsigned f = 0; f < 64; f++)
      for (unsigned q = 0; q < (1u << k); q++) {
        auto covered_spokes = f | (q << 6);
        for (unsigned i = 0; i < ends.size(); i++) {
          auto [a, b] = ends[i];
          if (!(covered_spokes & ((1u << a) | (1u << b))))
            uncovered[f][q] |= 1u << i;
        }
      }
  }
  bool certify(Mask graph, const std::vector<Old> &templates,
               std::array<unsigned long long, 4> &matched) const {
    // Materialize all matchings on actual new rim edges. For each, try all
    // selections of fresh spokes, testing the literal selected edge set.
    for (const auto &m : possible) {
      if (m.edges & ~graph)
        continue;
      for (auto old : templates) {
        if (m.ends & old.busy)
          continue;
        for (unsigned q = 0; q < (1u << k); q++) {
          Mask unhit = graph & uncovered[old.selected][q];
          Mask paid_rims = unhit | m.edges;
          int cost = old.deficit + std::popcount(q) + std::popcount(paid_rims) -
                     2 * std::popcount(m.edges);
          if (cost <= 0) {
            // Rebuild every triangle on the new rims. Establish packing
            // disjointness, spent-edge coverage and triangle coverage without
            // the unhit-edge table.
            Mask busy = old.busy, selected_spokes = old.selected | (q << 6);
            for (unsigned i = 0; i < ends.size(); i++)
              if (graph >> i & 1) {
                auto [a, b] = ends[i];
                Mask vs = (1u << a) | (1u << b);
                if (!(vs & selected_spokes) && !(paid_rims >> i & 1))
                  throw std::logic_error("uncovered triangle");
                if (m.edges >> i & 1) {
                  if ((vs & busy) || !(paid_rims >> i & 1))
                    throw std::logic_error("packing");
                  busy |= vs;
                }
              }
            ++matched[std::popcount(m.edges)];
            return true;
          }
        }
      }
    }
    return false;
  }
};
int main() {
  int index, pattern, num;
  while (std::cin >> index >> pattern >> num) {
    std::array<int, 6> degrees;
    for (int &x : degrees)
      std::cin >> x;
    std::vector<Old> templates(num);
    for (auto &s : templates)
      std::cin >> s.busy >> s.selected >> s.deficit;
    for (int k = 0; k <= 3; k++) {
      static const std::array<Problem, 4> problems{Problem(0), Problem(1),
                                                   Problem(2), Problem(3)};
      const auto &z = problems[k];
      unsigned long long canonical = 0, labelled = 0;
      std::array<unsigned long long, 4> matched{};
      // Enumerate actual k, allowing no padded spokes. Sort attachment masks
      // only; the internal graph is fully labelled even when rows are equal.
      for (unsigned graph = 0; graph < (1u << z.ends.size()); graph++) {
        std::array<unsigned, 3> row{};
        std::array<int, 9> deg{};
        for (int a = 0; a < 6; a++)
          deg[a] = degrees[a];
        bool sorted = true;
        int multiplicity = 1;
        for (int j = 0; j < k; j++) {
          row[j] = (graph >> (6 * j)) & 63;
          if (j && row[j] < row[j - 1]) {
            sorted = false;
            break;
          }
          int repeated = 1;
          while (repeated <= j && row[j - repeated] == row[j])
            ++repeated;
          multiplicity = multiplicity * (j + 1) / repeated;
        }
        if (!sorted)
          continue;
        for (Mask e = graph; e; e &= e - 1) {
          auto [a, b] = z.ends[std::countr_zero(e)];
          ++deg[a];
          ++deg[b];
        }
        bool ok = true;
        for (int i = 0; i < 6 + k; i++)
          if (deg[i] < 2 || deg[i] > 5) {
            ok = false;
            break;
          }
        if (!ok)
          continue;
        if (!z.certify(graph, templates, matched)) {
          std::cerr << "gap " << index << ' ' << pattern << ' ' << k << ' '
                    << graph << '\n';
          return 1;
        }
        canonical++;
        labelled += multiplicity;
      }
      std::cout << index << ' ' << pattern << ' ' << k << ' ' << canonical
                << ' ' << labelled;
      for (auto c : matched)
        std::cout << ' ' << c;
      std::cout << '\n';
    }
  }
}
