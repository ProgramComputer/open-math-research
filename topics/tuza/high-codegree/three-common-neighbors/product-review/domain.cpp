// Independently regenerate the raw retained sites and check their stored
// relabelings.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using U = uint32_t;
U bit(int j) { return U(1) << j; }
struct Site {
  U code, row, orbit, perm;
};
void need(bool x, const char *m) {
  if (!x)
    throw std::runtime_error(m);
}
struct Cone {
  std::array<U, 11> n{};
  std::array<signed char, 2048> memo;
  void add(int i, int j) {
    n[i] |= bit(j);
    n[j] |= bit(i);
  }
  int matching(U w) {
    if (!w)
      return 0;
    auto &s = memo[w];
    if (s >= 0)
      return s;
    int a = std::countr_zero(w);
    w ^= bit(a);
    int v = matching(w);
    for (U z = n[a] & w; z; z &= z - 1)
      v = std::max(v, 1 + matching(w ^ (z & -z)));
    return s = v;
  }
  bool reduces() {
    memo.fill(-1);
    int limit = matching(2047);
    for (U paid = 0; paid < 2048; paid++) {
      int need = std::max(1, std::popcount(paid));
      if (need > limit)
        continue;
      U free = 2047 ^ paid, ends = 0;
      bool valid = true;
      for (U s = free; s; s &= s - 1) {
        int i = std::countr_zero(s);
        U nb = n[i] & free;
        if (std::popcount(nb) > 1) {
          valid = false;
          break;
        }
        if (nb)
          ends |= bit(i);
      }
      if (valid && std::popcount(ends) / 2 + matching(2047 ^ ends) >= need)
        return true;
    }
    return false;
  }
  bool excessive() const {
    for (U neighborhood : n) {
      int triangles = 0;
      for (U s = neighborhood; s;) {
        int a = std::countr_zero(s);
        s ^= bit(a);
        triangles += std::popcount(n[a] & s);
      }
      if (triangles > 5)
        return true;
    }
    return false;
  }
};
std::array<std::array<int, 4>, 24> perms;
std::array<std::array<int, 5>, 120> priv;
// An orbit contains all common tip relabelings and every private relabeling
// for which the contact words are sorted. Record the tip map explicitly.
struct OrbitIndex {
  struct Label {
    U orbit, perm;
  };
  std::unordered_map<U, Label> labels;
  std::array<std::array<U, 1024>, 120> rims{};
  std::vector<U> representatives;
  OrbitIndex(int edge[5][5]) {
    for (int r = 0; r < 120; r++) {
      const auto &p = priv[r];
      for (U e = 0; e < 1024; e++) {
        for (int i = 0; i < 5; i++)
          for (int j = i + 1; j < 5; j++)
            if ((e << 20) & bit(edge[p[i]][p[j]]))
              rims[r][e] |= bit(edge[i][j]);
      }
    }
  }
  Label locate(U code) {
    if (auto i = labels.find(code); i != labels.end())
      return i->second;
    U orbit = representatives.size();
    representatives.push_back(code);
    for (U k = 0; k < 24; k++) {
      std::array<U, 5> m{};
      for (int i = 0; i < 5; i++)
        for (int j = 0; j < 4; j++)
          if (code & bit(4 * i + j))
            m[i] |= bit(perms[k][j]);
      auto ordered = m;
      std::sort(ordered.begin(), ordered.end());
      U low = 0;
      for (int i = 0; i < 5; i++)
        low |= ordered[i] << (4 * i);
      for (int a = 0; a < 120; a++) {
        const auto &p = priv[a];
        bool valid = true;
        for (int j = 0; j < 5; j++)
          if (m[p[j]] != ordered[j]) {
            valid = false;
            break;
          }
        if (valid)
          labels.emplace(low | rims[a][code >> 20], Label{orbit, k});
      }
    }
    return labels.at(code);
  }
};
int main(int argc, char **argv) {
  bool generate = argc == 4 && std::string(argv[3]) == "--generate";
  need(argc == 3 || generate, "expected map and representatives [--generate]");
  std::array<int, 4> s4{0, 1, 2, 3};
  int h = 0;
  do {
    perms[h++] = s4;
  } while (std::next_permutation(s4.begin(), s4.end()));
  std::array<int, 5> s5{0, 1, 2, 3, 4};
  h = 0;
  do {
    priv[h++] = s5;
  } while (std::next_permutation(s5.begin(), s5.end()));
  int where[5][5]{};
  for (int i = 0, j = 20; i < 5; i++)
    for (int k = i + 1; k < 5; k++, j++)
      where[i][k] = where[k][i] = j;
  OrbitIndex index(where);
  std::ifstream rm, rf;
  std::ofstream wm, wf;
  if (generate) {
    wm.open(argv[1], std::ios::binary);
    wf.open(argv[2], std::ios::binary);
    need(wm && wf, "failed to create generated domain");
  } else {
    rm.open(argv[1], std::ios::binary);
    rf.open(argv[2], std::ios::binary);
  }
  std::vector<U> rep;
  U temp;
  while (rf.read((char *)&temp, 4))
    rep.push_back(temp);
  need(generate || rep.size() == 31033, "representative count");
  std::vector<bool> represented(rep.size());
  long admitted = 0, one = 0, excess = 0, total = 0;
  std::array<U, 5> masks{};
  auto scan = [&](auto &&self, int i, U min, U low) -> void {
    if (i < 5) {
      for (U r = min; r < 16; r++) {
        masks[i] = r;
        self(self, i + 1, r, low | (r << (4 * i)));
      }
      return;
    }
    for (int j = 0; j < 4; j++) {
      int n = 0;
      for (U m : masks)
        n += (m >> j) & 1;
      if (n > 3)
        return;
    }
    for (U inside = 0; inside < 1024; inside++) {
      U code = low | (inside << 20);
      Cone g;
      g.add(9, 10);
      for (int a = 5; a < 9; a++) {
        g.add(a, 9);
        g.add(a, 10);
      }
      for (int q = 0; q < 5; q++) {
        for (int k = 0; k < 4; k++)
          if (masks[q] & bit(k))
            g.add(q, 5 + k);
        for (int v = q + 1; v < 5; v++)
          if (code & bit(where[q][v]))
            g.add(q, v);
      }
      bool ok = true;
      for (int j = 0; j < 5; j++) {
        int deg = std::popcount(g.n[j]);
        if (deg == 1 || deg > 5)
          ok = false;
      }
      if (!ok)
        continue;
      ++total;
      if (g.excessive()) {
        ++excess;
        continue;
      }
      if (g.reduces()) {
        ++one;
        continue;
      }
      ++admitted;
      if (generate) {
        const auto k = index.locate(code);
        const Site record{code, 0, k.orbit, k.perm};
        wm.write(reinterpret_cast<const char *>(&record), sizeof record);
        continue;
      }
      Site m;
      need(bool(rm.read((char *)&m, sizeof m)) && m.code == code,
           "missing or reordered raw wing");
      need(m.orbit < rep.size() && m.perm < 24, "orbit range");
      represented[m.orbit] = true;
      U origin = rep[m.orbit];
      auto p = perms[m.perm];
      std::array<U, 5> renamed{};
      for (int j = 0; j < 5; j++)
        for (int a = 0; a < 4; a++)
          if (origin & bit(4 * j + a))
            renamed[j] |= bit(p[a]);
      bool iso = false;
      for (auto &private_order : priv) {
        bool same = true;
        for (int j = 0; j < 5; j++)
          if (masks[j] != renamed[private_order[j]]) {
            same = false;
            break;
          }
        if (!same)
          continue;
        for (int j = 0; j < 5; j++)
          for (int k = j + 1; k < 5; k++)
            if (((origin >> where[private_order[j]][private_order[k]]) & 1) !=
                ((code >> where[j][k]) & 1))
              same = false;
        if (same) {
          iso = true;
          break;
        }
      }
      need(iso, "reported tip permutation does not transport this raw wing "
                "from its representative");
    }
  };
  scan(scan, 0, 0, 0);
  if (generate) {
    rep = index.representatives;
    wf.write(reinterpret_cast<const char *>(rep.data()),
             rep.size() * sizeof(U));
    need(bool(wm) && bool(wf), "failed writing generated domain");
    need(index.labels.size() == (size_t)admitted,
         "missing or extra orbit images");
  }
  need(rep.size() == 31033 && admitted == 862060, "regenerated census differs");
  char trailing;
  need(!rm.get(trailing), "extra raw sites");
  need(std::all_of(represented.begin(), represented.end(),
                   [](bool x) { return x; }),
       "unused representative");
  std::cout << "raw candidates " << total << ", four-clique rejections "
            << excess << ", cone reductions " << one << ", retained "
            << admitted << ", orbits " << rep.size() << "\n";
}
