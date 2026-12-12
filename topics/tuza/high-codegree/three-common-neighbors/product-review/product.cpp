// Replay the certificate as a partition of the raw-wing Cartesian cube.
// Only ancestor sets are kept while reconstructing membership and coordinate
// ranges.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using Id = uint32_t;
using Mask = uint64_t;
using Triple = std::array<int, 3>;
using Rule = std::array<int, 4>;
template <class T> std::vector<T> binary(std::string path) {
  std::ifstream f(path, std::ios::binary | std::ios::ate);
  if (!f)
    throw std::runtime_error(path);
  auto size = f.tellg();
  if (size < 0 || size % sizeof(T))
    throw std::runtime_error("bad file size " + path);
  std::vector<T> out(size / sizeof(T));
  f.seekg(0);
  if (!f.read((char *)out.data(), size))
    throw std::runtime_error("truncated " + path);
  return out;
}
void need(bool x, const char *m) {
  if (!x)
    throw std::runtime_error(m);
}
struct Site {
  Id code, row, orbit, perm;
};
struct Oracle {
  std::vector<Site> sites;
  std::vector<std::array<signed char, 256>> ordinary;
  std::vector<std::array<signed char, 2048>> extra;
  std::array<std::array<int, 256>, 24> oriented{};
  std::array<std::array<int, 4>, 24> tip{};
  std::vector<std::array<signed char, 5>> resources;
  std::vector<std::array<signed char, 8>> other;
  Oracle(std::string path, std::string plain)
      : sites(binary<Site>(path + "/map.bin")),
        ordinary(binary<std::array<signed char, 256>>(plain)) {
    need(sites.size() == 862060 && ordinary.size() == 31033, "incomplete data");
    for (int j = 0; j < 31033; j += 500) {
      auto chunk = binary<std::array<signed char, 2048>>(
          path + "/prices-" + std::to_string(j) + ".bin");
      need(chunk.size() == (unsigned)std::min(500, 31033 - j),
           "incomplete protected data");
      extra.insert(extra.end(), chunk.begin(), chunk.end());
    }
    std::array<int, 4> p{0, 1, 2, 3};
    int j = 0;
    do {
      for (int k = 0; k < 4; k++)
        tip[j][p[k]] = k;
      // Construct the raw mask/images from each candidate representative mask.
      for (int v = 0; v < 256; v++) {
        int outcome = 0;
        for (int k = 0; k < 8; k++)
          if (v & (1 << k))
            outcome |= 1 << (p[k % 4] + 4 * (k / 4));
        oriented[j][outcome] = v;
      }
      ++j;
    } while (std::next_permutation(p.begin(), p.end()));
    for (auto &v : sites) {
      std::array<signed char, 5> r{};
      for (int a = 0; a < 4; a++)
        for (int t = 0; t < 5; t++)
          r[a] -= (v.code >> (4 * t + a)) & 1;
      resources.push_back(r);
      std::array<signed char, 8> predicates{};
      int h = 0;
      for (int a = 0; a < 4; a++)
        for (int b = a + 1; b < 4; b++, h++)
          for (int j = 0; j < 5; j++) {
            const Id row = (v.code >> (4 * j)) & 15;
            if ((row & (1 << a)) && (row & (1 << b)))
              predicates[h]--;
          }
      for (int j = 0; j < 2; j++)
        predicates[6 + j] = r[2 + j] - r[1 + j];
      other.push_back(predicates);
    }
  }
  int get(Id i, int k) const {
    if (k >= 2309)
      return other[i][k - 2309];
    auto s = sites[i];
    if (k >= 256 && k <= 260)
      return resources[i][k - 256];
    if (k < 256)
      return ordinary[s.orbit][oriented[s.perm][k]];
    const int p = k - 261;
    return extra[s.orbit][512 * tip[s.perm][p / 512] + 256 * ((p / 256) % 2) +
                          oriented[s.perm][p % 256]];
  }
  void old_profiles() {
    constexpr size_t count = 561542;
    std::vector<std::array<signed char, 261>> rows(count);
    std::vector<Id> first(count), refs(count);
    for (size_t j = 0; j < count; j++) {
      need(bool(std::cin.read((char *)&first[j], 4)) &&
               bool(std::cin.read((char *)rows[j].data(), 261)),
           "ordinary table truncation");
    }
    char b;
    need(!std::cin.get(b), "extra ordinary rows");
    for (Id i = 0; i < sites.size(); i++) {
      const auto &s = sites[i];
      need(s.row < count, "ordinary row range");
      if (!refs[s.row]++)
        need(s.code == first[s.row], "wrong ordinary representative");
      auto &row = rows[s.row];
      for (int k = 0; k < 261; k++)
        if (get(i, k) != row[k]) {
          std::cerr << "raw ordinary discrepancy at " << s.code
                    << ", coordinate " << k << ": " << get(i, k) << " versus "
                    << int(row[k]) << "\n";
          throw std::runtime_error("ordinary mismatch");
        }
    }
    need(std::all_of(refs.begin(), refs.end(), [](Id n) { return n != 0; }),
         "unused historical row");
    std::cout << "All 261 ordinary and resource entries agree on all "
              << sites.size() << " raw wings.\n";
  }
};
struct Group {
  std::map<int, std::map<int, int>> children;
  std::map<int, Mask> levels;
  std::vector<Id> gap_codes;
  size_t size = 0;
  bool gap = false;
};
struct Step {
  char kind;
  int rule;
};
struct Replay {
  const Oracle &oracle;
  std::vector<Rule> rules;
  std::vector<Group> groups{1};
  std::map<Triple, Step> nodes;
  std::set<Triple> finished, visiting;
  std::map<int, Triple> gaps;
  long leaves = 0, protected_leaves = 0;
  Replay(const Oracle &o, std::string data, std::string rulepath) : oracle(o) {
    std::ifstream rf(rulepath);
    Rule r;
    while (rf >> r[0] >> r[1] >> r[2] >> r[3])
      rules.push_back(r);
    std::ifstream gf(data + "/restrictions.tsv");
    int id, parent, k, val;
    while (gf >> id >> parent >> k >> val) {
      need(id == (int)groups.size() && parent >= 0 && parent < id && k >= 0 &&
               k < 2317,
           "bad group labels");
      need(groups[parent].children[k].emplace(val, id).second,
           "duplicate child definition");
      groups[parent].levels[k] = 0;
      groups.emplace_back();
    }
    std::ifstream df(data + "/decisions.tsv");
    Triple t;
    char m;
    int j;
    while (df >> t[0] >> t[1] >> t[2] >> m >> j) {
      need(std::is_sorted(t.begin(), t.end()) && t[0] >= 0 &&
               t[2] < (int)groups.size() && nodes.emplace(t, Step{m, j}).second,
           "invalid decision key");
      if (m == 'G') {
        need(gaps.emplace(j, t).second, "duplicate gap id");
        for (int g : t)
          groups[g].gap = true;
        continue;
      }
      need((m == 'L' || m == 'S') && j >= 0 && j < (int)rules.size(),
           "invalid step");
      for (int a = 0; a < 3; a++)
        groups[t[a]].levels[rules[j][a + 1]] = 0;
    }
  }
  void rebuild(int j, const std::vector<Id> &members) {
    auto &g = groups[j];
    need(!members.empty() && !g.size, "empty or duplicate group");
    g.size = members.size();
    if (g.gap) {
      for (Id i : members)
        g.gap_codes.push_back(oracle.sites[i].code);
      std::sort(g.gap_codes.begin(), g.gap_codes.end());
    }
    for (auto &[k, levels] : g.levels) {
      auto it = g.children.find(k);
      if (it == g.children.end()) {
        for (Id i : members) {
          int v = oracle.get(i, k);
          need(v >= -16 && v <= 16, "price outside bit range");
          levels |= Mask(1) << (v + 16);
        }
        continue;
      }
      std::array<std::vector<Id>, 33> buckets;
      for (Id i : members) {
        int v = oracle.get(i, k);
        need(v >= -16 && v <= 16, "price outside bit range");
        levels |= Mask(1) << (v + 16);
        buckets[v + 16].push_back(i);
      }
      for (auto [v, child] : it->second) {
        const auto &sub = buckets.at(v + 16);
        need(!sub.empty() && sub.size() < members.size(),
             "nonproper restriction");
        rebuild(child, sub);
      }
    }
  }
  int restrict(int g, int k, int v) {
    auto &a = groups[g];
    if (std::has_single_bit(a.levels.at(k)))
      return g;
    return a.children.at(k).at(v);
  }
  void visit(Triple t) {
    std::sort(t.begin(), t.end());
    if (finished.count(t))
      return;
    need(visiting.insert(t).second, "decision cycle");
    auto step = nodes.at(t);
    if (step.kind != 'G') {
      const auto &r = rules.at(step.rule);
      std::array<Mask, 3> m{};
      int max = r[0];
      for (int i = 0; i < 3; i++) {
        m[i] = groups[t[i]].levels.at(r[i + 1]);
        need(m[i], "empty coordinate");
        max += int(std::bit_width(m[i])) - 17;
      }
      if (step.kind == 'L') {
        need(max <= 0, "positive literal/resource leaf");
        leaves++;
        protected_leaves += (r[1] >= 261 && r[1] < 2309);
      } else {
        int children = 0;
        for (Mask p = m[0]; p; p &= p - 1)
          for (Mask q = m[1]; q; q &= q - 1)
            for (Mask s = m[2]; s; s &= s - 1) {
              Triple v{std::countr_zero(p) - 16, std::countr_zero(q) - 16,
                       std::countr_zero(s) - 16};
              if (r[0] + v[0] + v[1] + v[2] <= 0)
                continue;
              Triple c;
              int changed = 0;
              for (int i = 0; i < 3; i++) {
                c[i] = restrict(t[i], r[i + 1], v[i]);
                changed += c[i] != t[i];
              }
              need(changed, "unshrunk product");
              visit(c);
              children++;
            }
        need(children > 0, "redundant split");
      }
    }
    visiting.erase(t);
    finished.insert(t);
  }
  void run(std::string gap_path, bool has_full) {
    std::vector<Id> indices(oracle.sites.size());
    for (Id i = 0; i < indices.size(); i++)
      indices[i] = i;
    rebuild(0, indices);
    for (auto &g : groups)
      need(g.size > 0, "unvisited restriction");
    if (has_full) {
      int two = restrict(0, 256, -2), three = restrict(0, 256, -3);
      visit({two, three, three});
    } else
      visit({0, 0, 0});
    need(finished.size() == nodes.size(), "unreachable decisions");
    std::cout << "Product " << nodes.size() << " nodes, " << leaves
              << " leaves, " << protected_leaves << " protected leaves, "
              << groups.size() << " subsets, " << gaps.size()
              << " gap boxes.\n";
    if (gaps.empty()) {
      need(gap_path == "-", "unexpected comparison with gap data");
      return;
    }
    std::ifstream infile(gap_path);
    long volume = 0;
    for (int j = 0; j < (int)gaps.size(); j++) {
      auto t = gaps.at(j);
      long term = 1;
      for (int g : t) {
        size_t n;
        need(bool(infile >> n) && n == groups[g].gap_codes.size(), "gap size");
        std::vector<Id> claimed(n);
        for (auto &v : claimed)
          need(bool(infile >> v), "truncated gap");
        std::sort(claimed.begin(), claimed.end());
        need(claimed == groups[g].gap_codes, "gap facets differ in raw IDs");
        term *= n;
      }
      volume += term;
    }
    std::string extra;
    need(!(infile >> extra), "extra gap data");
    std::cout << "All residual facet lists match, weighted products " << volume
              << ".\n";
  }
};
int main(int argc, char **argv) {
  need(argc == 4 || argc == 7,
       "protected directory, representative ordinary binary, mode [certificate "
       "directory rule table gap path]");
  Oracle oracle(argv[1], argv[2]);
  std::string mode = argv[3];
  if (mode == "old") {
    oracle.old_profiles();
    return 0;
  }
  need(argc == 7 && (mode == "product" || mode == "full"), "invalid mode");
  Replay(oracle, argv[4], argv[5]).run(argv[6], mode == "full");
}
