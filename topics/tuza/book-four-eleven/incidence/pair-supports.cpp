// Exact side/core support scan, followed by root/type arc consistency.
// See README.md for the boundary semantics and why a nonpositive sum removes
// a gluing. Failed transfer choices are supports, not counterexamples to Tuza.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Profile = std::array<int, 256>;
struct Root {
  std::string graph;
  int vertex, type;
  Profile costs;
};
struct ExtraRoot {
  int vertex;
  std::set<int> opposite_types;
};
} // namespace

int main(int argc, char **argv) {
  if (argc != 8 && argc != 9) {
    std::cerr << "usage: pair-supports types profiles core shape output-types "
                 "output-maps output-removals [extra-root-constraints]\n";
    return 1;
  }
  try {
    int shape = std::stoi(argv[4]);
    if (shape != 1 && shape != 2)
      throw std::invalid_argument("shape must be 1 or 2");
    std::ifstream type_input(argv[1]), profile_input(argv[2]),
        core_input(argv[3]);
    if (!type_input || !profile_input || !core_input)
      throw std::runtime_error("could not open an input");
    std::vector<std::string> types;
    std::map<std::string, int> type_id;
    std::string name;
    while (type_input >> name) {
      if (type_id.contains(name))
        throw std::invalid_argument("duplicate component type");
      type_id[name] = types.size();
      types.push_back(name);
    }
    std::vector<Root> roots;
    Root row;
    while (profile_input >> row.graph >> row.vertex) {
      row.type = type_id.at(row.graph);
      for (int &cost : row.costs)
        if (!(profile_input >> cost))
          throw std::invalid_argument("incomplete side profile");
      roots.push_back(row);
    }
    std::vector<std::array<int, 3>> core;
    std::array<int, 3> entry;
    while (core_input >> entry[0] >> entry[1] >> entry[2]) {
      if (entry[0] < 0 || entry[0] >= 256 || entry[1] < 0 || entry[1] >= 256)
        throw std::invalid_argument("invalid core state");
      core.push_back(entry);
    }
    if (roots.empty() || core.empty())
      throw std::invalid_argument("empty root or core catalogue");
    std::stable_sort(core.begin(), core.end(),
                     [](auto a, auto b) { return a[2] < b[2]; });

    std::vector<std::array<int, 4>> permutations;
    std::array<int, 4> permutation{0, 1, 2, 3};
    do {
      bool preserves = shape == 1 ? (permutation[0] < 2 && permutation[1] < 2)
                                  : (permutation[0] / 2 == permutation[1] / 2 &&
                                     permutation[2] / 2 == permutation[3] / 2);
      if (preserves)
        permutations.push_back(permutation);
    } while (std::next_permutation(permutation.begin(), permutation.end()));
    std::vector<std::vector<Profile>> oriented(roots.size());
    for (int j = 0; j < static_cast<int>(roots.size()); ++j)
      for (auto p : permutations) {
        std::array<int, 16> image{};
        for (int mask = 0; mask < 16; ++mask)
          for (int c = 0; c < 4; ++c)
            if (mask >> c & 1)
              image[mask] |= 1 << p[c];
        Profile transformed;
        for (int spent = 0; spent < 16; ++spent)
          for (int covered = 0; covered < 16; ++covered)
            transformed[16 * spent + covered] =
                roots[j].costs[16 * image[spent] + image[covered]];
        oriented[j].push_back(transformed);
      }

    std::vector<std::vector<int>> type_roots(types.size());
    for (int i = 0; i < static_cast<int>(roots.size()); ++i)
      type_roots[roots[i].type].push_back(i);
    std::vector<std::set<int>> support(roots.size());
    std::ofstream maps(argv[6]), removals(argv[7]);
    if (!maps || !removals)
      throw std::runtime_error("could not open an output");
    std::uint64_t tested = 0, failures = 0, comparisons = 0,
                  supported_pairs = 0;
    for (int i = 0; i < static_cast<int>(roots.size()); ++i)
      for (int j = i; j < static_cast<int>(roots.size()); ++j) {
        bool supported = false;
        for (int k = 0; k < static_cast<int>(permutations.size()); ++k) {
          ++tested;
          bool certificate = false;
          for (auto c : core) {
            ++comparisons;
            if (c[2] + roots[i].costs[c[0]] + oriented[j][k][c[1]] <= 0) {
              certificate = true;
              break;
            }
          }
          if (certificate)
            continue;
          ++failures;
          supported = true;
          support[i].insert(roots[j].type);
          support[j].insert(roots[i].type);
          maps << roots[i].graph << '\t' << roots[i].vertex << '\t'
               << roots[j].graph << '\t' << roots[j].vertex << '\t';
          for (int c : permutations[k])
            maps << c;
          maps << '\n';
        }
        supported_pairs += supported;
      }

    std::vector<std::vector<ExtraRoot>> extra(types.size());
    if (argc == 9) {
      std::ifstream input(argv[8]);
      if (!input)
        throw std::runtime_error("could not open extra constraints");
      int vertex, count;
      while (input >> name >> vertex >> count) {
        ExtraRoot constraint{vertex, {}};
        for (int i = 0; i < count; ++i) {
          std::string target;
          if (!(input >> target))
            throw std::invalid_argument("incomplete extra constraint");
          constraint.opposite_types.insert(type_id.at(target));
        }
        extra[type_id.at(name)].push_back(constraint);
      }
    }
    std::vector<bool> active(types.size(), true);
    auto any_active = [&](const std::set<int> &targets) {
      return std::any_of(targets.begin(), targets.end(),
                         [&](int target) { return active[target]; });
    };
    auto rooted_count = [&]() {
      int count = 0;
      for (int t = 0; t < static_cast<int>(types.size()); ++t)
        count += active[t] && !type_roots[t].empty();
      return count;
    };
    std::cout << "types_initial " << types.size() << '\n'
              << "rooted_types_initial " << rooted_count() << '\n'
              << "roots " << roots.size() << '\n'
              << "core_templates " << core.size() << '\n'
              << "bijections " << tested << '\n'
              << "uncovered_bijections " << failures << '\n'
              << "supported_root_pairs " << supported_pairs << '\n'
              << "template_comparisons " << comparisons << '\n';
    int round = 0;
    while (true) {
      std::vector<std::array<int, 3>> remove;
      for (int t = 0; t < static_cast<int>(types.size()); ++t) {
        if (!active[t])
          continue;
        bool found = false;
        for (int r : type_roots[t])
          if (!any_active(support[r])) {
            remove.push_back({t, roots[r].vertex, shape});
            found = true;
            break;
          }
        if (!found)
          for (const auto &constraint : extra[t])
            if (!any_active(constraint.opposite_types)) {
              remove.push_back({t, constraint.vertex, 2});
              break;
            }
      }
      if (remove.empty())
        break;
      ++round;
      for (auto [type, vertex, failed_shape] : remove) {
        active[type] = false;
        removals << round << '\t' << types[type] << '\t' << vertex << '\t'
                 << failed_shape << '\n';
      }
      std::cout << "round " << round << ' ' << remove.size() << ' '
                << std::count(active.begin(), active.end(), true) << '\n';
    }
    std::ofstream retained(argv[5]);
    if (!retained)
      throw std::runtime_error("could not open retained types");
    for (int t = 0; t < static_cast<int>(types.size()); ++t)
      if (active[t])
        retained << types[t] << '\n';
    std::cout << "types_final "
              << std::count(active.begin(), active.end(), true) << '\n'
              << "rooted_types_final " << rooted_count() << '\n';
  } catch (const std::exception &error) {
    std::cerr << "pair-supports: " << error.what() << '\n';
    return 1;
  }
}
