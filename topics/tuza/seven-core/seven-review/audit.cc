// Independent enumeration for the degree-seven boundary, its mixed-degree
// extension and the codegree-three obstruction.
//
// Compile with clang++ -std=c++17 -O3 -Wall audit.cc -o check
// Run ./check and compare stdout with audit.txt.
//
// Use lexicographic edge numbers on 11 vertices. For a pair, positions
// before c belong to both terminal lists. In three-center tests use one
// global graph, including any identifications of private leaf neighbors.
#ifdef NDEBUG
#error "This verification requires assertions"
#endif
#include <algorithm>

#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using E = uint64_t; // Edge subset
using V = unsigned; // Vertex subset
using Pair = pair<E, E>;
using Seq = vector<int>;
using L = vector<E>;
V v(int i) { return 1u << i; }
V all(int n) { return v(n) - 1; }
E e(int i, int j) {
  assert(i != j && i < 11 && j < 11);
  if (j < i)
    swap(i, j);
  return 1ULL << (i * (21 - i) / 2 + j - i - 1);
}
int cnt(E a) { return __builtin_popcountll(a); }
int first(E a) { return __builtin_ctzll(a); }
Seq points(V s) {
  Seq t;
  while (s) {
    t.push_back(first(s));
    s &= s - 1;
  }
  return t;
}
E K[1 << 11];
V endpt[55];
E relabel(E g, const Seq &target) {
  E h = 0;
  while (g) {
    V p = endpt[first(g)];
    int a = first(p), b = first(p ^ v(a));
    h |= e(target.at(a), target.at(b));
    g &= g - 1;
  }
  return h;
}
E order(E g, const Seq &p) {
  E h = 0;
  for (unsigned i = 0; i < p.size(); i++)
    for (unsigned j = 0; j < i; j++)
      if (e(p[i], p[j]) & g)
        h |= e(i, j);
  return h;
}
V near(E g, int i) {
  V ans = 0;
  while (g) {
    V p = endpt[first(g)];
    if (p & v(i))
      ans |= p ^ v(i);
    g &= g - 1;
  }
  return ans;
}
V use(E g) {
  V ans = 0;
  while (g) {
    ans |= endpt[first(g)];
    g &= g - 1;
  }
  return ans;
}
L tri;
E triangle(E g) {
  for (E p : tri)
    if ((g & p) == p)
      return p;
  return 0;
}
vector<V> sets(V a, int n) {
  vector<V> b;
  for (V s = a; s; s = (s - 1) & a)
    if (cnt(s) == n)
      b.push_back(s);
  return b;
}
L matching(E g, V free, int want) {
  if (want == 0)
    return {0};
  if (cnt(free) < 2 * want)
    return {};
  int i = first(free);
  free ^= v(i);
  L ans = matching(g, free, want);
  for (auto j : points(near(g, i) & free))
    for (auto f : matching(g, free ^ v(j), want - 1))
      ans.push_back(f | e(i, j));
  return ans;
}
// All triangle-free graphs on seven labels with no independent four-set.
// Test containment directly for every three-edge matching.
L need7;
bool valid(E g) {
  for (int i = 0; i < 7; i++)
    if (cnt(near(g, i)) < 2)
      return false;
  for (int d = 1; d <= 3; d++)
    for (auto a : matching(g, all(7), d)) {
      E lost = (g ^ a) & ~K[all(7) ^ use(a)];
      for (auto s : sets(all(7), 7 - d))
        if (!(lost & K[s]))
          return false;
      if (d == 3) {
        bool found = false;
        for (auto f : need7)
          if (!(f & ~(g ^ a))) {
            found = true;
            break;
          }
        if (!found)
          return false;
      }
    }
  return true;
}
struct H {
  E g;
  vector<V> stable;
};
vector<H> hard;
void init() {
  for (int i = 0; i < 11; i++)
    for (int j = 0; j < i; j++)
      endpt[first(e(i, j))] = v(i) | v(j);
  for (int s = 1; s < 2048; s++) {
    int a = first(s);
    K[s] = K[s ^ v(a)];
    for (int j : points(s ^ v(a)))
      K[s] |= e(a, j);
    if (cnt(s) == 3)
      tri.push_back(K[s]);
  }
  for (int n : {6, 7}) {
    auto q = sets(all(n), 4);
    for (E f = K[all(n)]; f; f = (f - 1) & K[all(n)]) {
      bool ok = true;
      for (auto t : q)
        if (!(K[t] & f)) {
          ok = false;
          break;
        }
      if (!ok || triangle(f))
        continue;
      if (n == 7)
        need7.push_back(f);
      else {
        H h{f, {}};
        for (auto t : sets(all(6), 3))
          if (!(K[t] & f))
            h.stable.push_back(t);
        hard.push_back(h);
      }
    }
  }
  cout << "6,7 obstructions " << hard.size() << " " << need7.size() << endl;
}
// An equally strong test for pairs: any terminals we keep determine
// which residual edges we must additionally pay. No signature pruning.
L qs;
vector<Pair> obstacles(int c) {
  V both = all(c);
  E shared = K[both];
  vector<Pair> fail;
  for (auto &a : hard)
    for (auto &b : hard) {
      if ((a.g ^ b.g) & shared)
        continue;
      bool done = false;
      for (V i : a.stable)
        for (V j : b.stable)
          if (!(i & j & both))
            done = true;
      if (done)
        continue;
      for (V i : qs) {
        if ((a.g & K[i]) & ~shared)
          continue;
        for (V j : qs) {
          E pay = (a.g & K[i]) | (b.g & K[j]);
          if ((pay & ~shared) || cnt(pay) > 2)
            continue;
          if (12 - cnt(i) - cnt(j) + cnt(pay) + bool(i & j & both) <= 6) {
            done = true;
            break;
          }
        }
        if (done)
          break;
      }
      if (!done)
        fail.emplace_back(a.g, b.g);
    }
  sort(fail.begin(), fail.end(), [](Pair a, Pair b) {
    return cnt(a.first) + cnt(a.second) < cnt(b.first) + cnt(b.second);
  });
  vector<Pair> minimal;
  for (auto [a, b] : fail) {
    bool contains = false;
    for (auto [x, y] : minimal)
      if (!(x & ~a) && !(y & ~b)) {
        contains = true;
        break;
      }
    if (!contains)
      minimal.emplace_back(a, b);
  }
  cout << " raw " << fail.size() << " minimal " << minimal.size();
  return minimal;
}
bool survives(E a, E b, int c, const vector<Pair> &bad) {
  E shared = K[all(c)];
  for (int skip = -1; skip < c; skip++) {
    V rem = all(6) ^ (skip < 0 ? 0 : v(skip));
    auto A = matching(a, rem, cnt(rem) / 2), B = matching(b, rem, cnt(rem) / 2);
    for (auto x : A)
      for (auto y : B) {
        if (x & y & shared)
          continue;
        E f = a & ~(x | (y & shared)), g = b & ~(y | (x & shared));
        bool met = false;
        for (auto [p, q] : bad)
          if (!(p & ~f) && !(q & ~g)) {
            met = true;
            break;
          }
        if (!met)
          return false;
      }
  }
  return true;
}
set<E> singles, rooted[7];
map<E, set<E>> attach[7];
E canon(E g, int c, bool privOnly) {
  E r = ~0ULL;
  Seq p = points(all(6));
  do {
    do {
      r = min(r, order(g, p));
    } while (next_permutation(p.begin() + c, p.end()));
  } while (!privOnly && next_permutation(p.begin(), p.begin() + c));
  return r;
}
pair<int, E> oriented(E g, int i) {
  V common = near(g, i);
  Seq p = points(common);
  for (auto j : points(all(7) ^ (common | v(i))))
    p.push_back(j);
  return {cnt(common), order(g, p)};
}
const set<E> &choices(E g, int i) {
  auto [c, a] = oriented(g, i);
  return attach[c][canon(a, c, true)];
}
// Enumerate the seven-vertex graphs up to arbitrary permutations first.
// Root each surviving graph at every possible position. Restore all common
// terminal orders in the attachments after gluing the two links.
void glued() {
  for (int k : {3, 4})
    for (auto s : sets(all(6), k))
      qs.push_back(s);
  unordered_set<E> done;
  for (E g = K[all(7)]; g; g = (g - 1) & K[all(7)]) {
    if (done.count(g))
      continue;
    Seq p = points(all(7));
    do {
      done.insert(order(g, p));
    } while (next_permutation(p.begin(), p.end()));
    if (!valid(g))
      continue;
    singles.insert(g);
    for (int i = 0; i < 7; i++) {
      auto [d, h] = oriented(g, i);
      rooted[d].insert(canon(h, d, false));
    }
  }
  cout << "single unrooted " << singles.size() << endl;
  for (int c = 2; c <= 6; c++) {
    cout << "c " << c << " roots " << rooted[c].size();
    auto bad = obstacles(c);
    set<E> right;
    Seq p = points(all(6));
    do {
      for (E a : rooted[c])
        right.insert(order(a, p));
    } while (next_permutation(p.begin(), p.begin() + c));
    int total = 0, remain = 0;
    set<Pair> orbit4;
    for (E a : rooted[c])
      for (E b : right) {
        if ((a ^ b) & K[all(c)])
          continue;
        total++;
        if (!survives(a, b, c, bad))
          continue;
        remain++;
        if (c == 4)
          assert((a & K[all(4)]) == K[all(4)]);
        Pair rep{~0ULL, ~0ULL};
        do {
          E x = canon(order(a, p), c, true), y = canon(order(b, p), c, true);
          if (c == 4)
            rep = min(rep, Pair{min(x, y), max(x, y)});
          attach[c][x].insert(y);
          attach[c][y].insert(x);
        } while (next_permutation(p.begin(), p.begin() + c));
        if (c == 4)
          orbit4.insert(rep);
      }
    if (c == 4) {
      assert(orbit4.size() == 3);
      cout << " pair orbits " << orbit4.size();
    }
    cout << " gluings " << total << " remain " << remain << endl;
  }
}
E norm(E g) {
  E r = ~0ULL;
  Seq p = points(all(7));
  do {
    r = min(r, order(g, p));
    swap(p[5], p[6]);
    r = min(r, order(g, p));
    swap(p[5], p[6]);
  } while (next_permutation(p.begin(), p.begin() + 5));
  return r;
}
map<E, E> marked;
// Compare the full set of unordered markings against the stated
// four path and three triangle patterns. Each pattern must occur once.
void mark() {
  for (auto f : singles)
    for (int i = 0; i < 7; i++)
      if (!choices(f, i).empty())
        for (int j = 0; j < i; j++)
          if (!choices(f, j).empty()) {
            auto p = points(all(7) ^ v(i) ^ v(j));
            p.push_back(i);
            p.push_back(j);
            marked[norm(order(f, p))] = 0;
          }
  cout << "marked " << marked.size() << endl;
  for (int c : {2, 3, 4})
    for (int m = 0; m <= (c == 4 ? 0 : 2); m++) {
      E f = K[all(5)] ^ (m ? e(0, 1) : 0) ^ (m > 1 ? e(3, 4) : 0);
      for (int i = 0; i < c; i++)
        f |= e(5, i) | e(6, 4 - i);
      if (c == 2)
        f |= e(5, 6);
      auto &a = marked.at(norm(f));
      assert(a == 0);
      a = f;
    }
  assert(marked.size() == 7);
}
// Paths. Explore a global residual graph. If it contains a triangle,
// branch on deleting each of the three edges. Any triangle-free
// subgraph is contained in some graph at a leaf of this tree.
long checked = 0, attempts = 0;
int alpha(E g, V a) {
  E f = g & K[a];
  if (!f)
    return cnt(a);
  V x = endpt[first(f)];
  V i = x & -x;
  return max(alpha(f, a ^ i), alpha(f, a ^ (x ^ i)));
}
struct Path {
  V l, r;
  L triangles;
  unordered_set<E> good, bad;
  bool check(E f) {
    if (good.count(f))
      return true;
    if (bad.count(f))
      return false;
    for (auto t : triangles)
      if ((t & f) == t) {
        while (t) {
          E h = t & -t;
          if (!check(f ^ h)) {
            bad.insert(f);
            return false;
          }
          t ^= h;
        }
        good.insert(f);
        return true;
      }
    checked++;
    int left = alpha(f, l), right = alpha(f, r);
    // Given the kept spokes I at the middle, a leaf with terminals A
    // saves max(alpha(A)-1,alpha(A-I)) after accounting for the
    // cost of paying or avoiding its edge to the middle.
    for (V i = all(5); i; i--) {
      if ((f & K[i]) || cnt(i) + left + right < 8)
        continue;
      int gain = cnt(i) + max(left - 1, alpha(f, l & ~i)) +
                 max(right - 1, alpha(f, r & ~i));
      if (gain >= 8) {
        good.insert(f);
        return true;
      }
    }
    bad.insert(f);
    return false;
  }
  int prove(E mid, E a, E b) {
    E g = mid | a | b;
    for (auto t : tri)
      if ((t & g) == t)
        triangles.push_back(t);
    // Pack precisely one central triangle, using the left center edge.
    for (int x : points(l & all(5))) {
      auto Ls = matching(a, l ^ v(x), 2), Rs = matching(b, r, 3),
           Ms = matching(mid, all(5) ^ v(x), 2);
      for (E z : Ms)
        for (E h : Ls)
          for (E k : Rs) {
            E deleted = z | h | k;
            if (cnt(deleted) != 7)
              continue;
            attempts++;
            if (good.size() > 1000000)
              good.clear();
            if (check(g ^ deleted))
              return 1;
          }
    }
    return 0;
  }
};
// Each right private position either identifies one unused left private
// vertex or gets an entirely new name. Right common names remain fixed.
void names(int c, Seq s, vector<Seq> &out) {
  if (s.size() == 6) {
    out.push_back(s);
    return;
  }
  for (int i = 5; i < 11 - c; i++)
    if (find(s.begin(), s.end(), i) == s.end()) {
      auto u = s;
      u.push_back(i);
      names(c, u, out);
    }
  s.push_back(11 - c + s.size() - c);
  names(c, s, out);
}
void allpaths() {
  for (auto [_, f] : marked)
    if (!(e(5, 6) & f)) {
      int c = cnt(near(f, 5));
      auto A = choices(f, 5), B = choices(f, 6);
      vector<Seq> right;
      names(c, points(near(f, 6)), right);
      Seq left = points(near(f, 5));
      for (int i = 5; i < 11 - c; i++)
        left.push_back(i);
      E mid = f & K[all(5)];
      int d[2] = {};
      for (auto a : A)
        for (auto b : B)
          for (auto seq : right) {
            Path p{};
            for (int i : left)
              p.l |= v(i);
            for (int i : seq)
              p.r |= v(i);
            E x = relabel(a, left), y = relabel(b, seq);
            assert(!((x ^ mid) & K[near(f, 5)]) &&
                   !((y ^ mid) & K[near(f, 6)]));
            if ((x ^ y) & K[p.l & p.r]) {
              d[0]++;
              continue;
            }
            int n = p.prove(mid, x, y);
            assert(n);
            d[n]++;
          }
      cout << "path " << c << " missing " << 10 - cnt(mid) << " profiles "
           << A.size() * B.size() * right.size() << " inconsistent " << d[0]
           << " reduced " << d[1] << endl;
    }
  cout << "path packings tried " << attempts << " terminal graph tests "
       << checked << endl;
}
// Triangles. Enumerate global residual edge subsets and try all
// independent sets, regardless of maximality.
V shared(int i) { return 3u << (2 * i); }
V terminals(int i) { return shared((i + 2) % 3) | shared(i) | v(i + 6); }
vector<V> spoke_order[3];
bool triCover(E f, int extra) {
  for (V i : spoke_order[0])
    if (!(K[i] & f))
      for (V j : spoke_order[1])
        if (!(K[j] & f))
          for (V k : spoke_order[2]) {
            if (cnt(i) + cnt(j) + cnt(k) < 8 + extra)
              break;
            if (K[k] & f)
              continue;
            int cost = extra + 15 - cnt(i) - cnt(j) - cnt(k) +
                       max(1, bool(i & j) + bool(i & k) + bool(j & k));
            if (cost <= 8)
              return true;
          }
  return false;
}
void triangles() {
  for (int i = 0; i < 3; i++)
    for (int d = 5; d; d--)
      for (V s : sets(terminals(i), d))
        spoke_order[i].push_back(s);
  E allEdges = K[terminals(0)] | K[terminals(1)] | K[terminals(2)];
  L cross{e(4, 0) | e(5, 1), e(0, 2) | e(1, 3), e(2, 4) | e(3, 5)};
  for (int second = 0; second < 2; second++) {
    E original = second ? allEdges : (allEdges ^ e(2, 3) ^ e(4, 5));
    L matching =
        second ? L{e(0, 1) | e(4, 6), cross[1], e(2, 3) | e(4, 8)} : cross;
    E used = 0;
    for (int i = 0; i < 3; i++) {
      E m = matching[i];
      assert(cnt(m) == 2 && cnt(use(m)) == 4 && !(use(m) & ~terminals(i)) &&
             !(m & ~original) && !(m & used));
      used |= m;
    }
    E g = original ^ used;
    int tests = 0, extra = 0;
    E pay = second ? e(4, 5) : e(0, 1);
    for (E f = g;; f = (f - 1) & g) {
      if (!triangle(f)) {
        tests++;
        if (!triCover(f, 0)) {
          assert((pay & f) && triCover(f ^ pay, 1));
          extra++;
        }
      }
      if (!f)
        break;
    }
    cout << "triangle " << second + 1 << " residuals " << tests
         << " needing payment " << extra << endl;
  }
}
// As for the equal-size pair, enumerate actual triples and four-sets.
// The payment is the number of residual terminal edges still internal to
// at least one of them. Only one shared edge may be paid in this test.
void mixed_test() {
  vector<H> hard7;
  auto ss = sets(all(7), 3);
  for (E f : need7) {
    H h{f, {}};
    for (V s : ss)
      if (!(K[s] & f))
        h.stable.push_back(s);
    hard7.push_back(h);
  }
  vector<V> q7 = ss;
  for (auto s : sets(all(7), 4))
    q7.push_back(s);
  for (int c = 3; c <= 6; c++) {
    V both = all(c);
    E shared = K[both];
    vector<Pair> fail;
    for (auto &a : hard)
      for (auto &b : hard7) {
        if ((a.g ^ b.g) & shared)
          continue;
        bool done = false;
        for (V i : a.stable) {
          for (V j : b.stable)
            if (!(i & j & both)) {
              done = true;
              break;
            }
          if (done)
            break;
        }
        if (done)
          continue;
        for (V i : qs) {
          if ((a.g & K[i]) & ~shared)
            continue;
          for (V j : q7) {
            E pay = (a.g & K[i]) | (b.g & K[j]);
            if ((pay & ~shared) || cnt(pay) > 1)
              continue;
            if (13 - cnt(i) - cnt(j) + cnt(pay) + bool(i & j & both) <= 7) {
              done = true;
              break;
            }
          }
          if (done)
            break;
        }
        if (!done)
          fail.emplace_back(a.g, b.g);
      }
    // At codegree three inspect every maximal terminal matching
    // separately. An obstruction may depend on the chosen packing.
    if (c == 3) {
      int count = 0;
      for (auto [p, q] : fail)
        assert(!((p | q) & shared));
      for (int x = 0; x < c; x++)
        for (E a : matching(K[all(6)], all(6) ^ v(x), 2))
          for (E b : matching(K[all(7)], all(7) ^ v(x), 3)) {
            bool blocked = false;
            for (auto [p, q] : fail)
              if (!(p & a) && !(q & b)) {
                blocked = true;
                break;
              }
            assert(blocked);
            count++;
          }
      cout << "obstructions with central " << count << endl;
      for (int n : {6, 7}) {
        auto a = matching(K[all(n)], all(n), 3);
        for (auto u : a) {
          bool blocked = false;
          for (const H &h : (n == 6 ? hard : hard7))
            if (!(h.g & (shared | u))) {
              blocked = true;
              break;
            }
          assert(blocked);
        }
        cout << "obstructions without central " << n << " " << a.size() << endl;
      }
    }
    int total = 0, retained = 0;
    for (E f : rooted[c])
      for (int x = 0; x < c; x++) {
        E allowed = (K[all(7)] ^ shared) | (f & shared);
        for (E b : matching(allowed, all(7) ^ v(x), 3)) {
          total++;
          auto small = matching(f & ~(b & shared), all(6) ^ v(x), 2);
          assert(!small.empty());
          bool wins = false;
          for (E a : small) {
            bool fails = false;
            for (auto [p, q] : fail)
              if (!(p & ~f) && !(p & a) && !(q & b)) {
                fails = true;
                break;
              }
            if (!fails) {
              wins = true;
              break;
            }
          }
          if (!wins) {
            retained++;
            assert(c == 3 && !(K[all(6)] & ~shared & ~f));
          }
        }
      }
    cout << "mixed " << c << " failed residual " << fail.size() << " tests "
         << total << " retained " << retained << endl;
  }
}
int main() {
  init();
  glued();
  mark();
  mixed_test();
  allpaths();
  triangles();
  cout << "PASS" << endl;
}
