// Reproduce the finite proof in four.md. Use C++17 with assertions.
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>

#include <cassert>
#include <iostream>
#include <vector>

using namespace std;
using I = unsigned;
int cnt(I a) { return __builtin_popcount(a); }
int pos(I a) { return __builtin_ctz(a); }
I lo(I a) { return a & -a; }
#define each(x, m) for (I x = (m); x; x ^= lo(x))
I e[8][8], P[4], V[4], D;
int n;
vector<I> tri;

long hist[5][2], single;
I adj[8];
// Branch on one unpaid demand, including the owner triangles.
// Single-owner pages with one D edge are paid by the type rules.
bool cover(I need, I bought, int k) {
  if (k < 0)
    return false;
  I w = 0;
  for (auto t : tri)
    if (!(t & bought) && (t & need) == t) {
      I b = t & D;
      if (cnt(b) < 2)
        continue;
      if (!w || cnt(b) < cnt(w))
        w = b;
    }
  if (!w)
    return true;
  each(z, w) if (cover(need, bought | lo(z), k - 1)) return true;
  return false;
}
// Each ordinary type 3 choice uses an owner edge and its opposite.
// We ignore any additional benefit from the opposite edge.
bool select(I R, I bought, I remain, int k) {
  if (remain) {
    int a = pos(remain);
    each(f, P[a]) if (select(R, bought | lo(f), remain ^ lo(remain),
                             k - 2)) return true;
    return false;
  }
  return cover(D | R, bought, k);
}
// Recursively assign owner types using the restrictions visible on S.
// Unspecified bases may have tips outside S.
void test(int i, I R, I forced, I type3, int budget) {
  if (i == 4) {
    int n3 = cnt(type3);
    hist[n3][0]++;
    if (select(R, forced, type3, budget))
      return;
    // A single prescribed unit edge might be on any of the three spokes.
    // It suffices to find one owner for which every possibility works.
    bool pass = false;
    each(y, type3) {
      int j = pos(y);
      bool ok = true;
      each(f, P[j]) if (!select(R, forced | lo(f), type3 ^ lo(y), budget - 1))
          ok = false;
      if (ok)
        pass = true;
    }
    if (pass) {
      single++;
      return;
    }
    // For a prescribed edge at one owner, at most one other owner
    // can have a bad prescription with it.
    assert(n3 == 4 && n == 7 &&
           (R == (e[1][6] | e[2][3] | e[4][5]) ||
            R == (e[1][4] | e[2][5] | e[3][6])));
    I used = 0;
    for (int j = 0; j < 4; j++)
      for (int l = 0; l < j; l++) {
        int tot = 0;
        each(h, P[j]) each(f, P[l]) {
          I chosen = lo(h) | lo(f);
          I remaining = type3 ^ (1u << j) ^ (1u << l);
          if (!select(R, forced | chosen, remaining, budget - 2)) {
            assert(!(used & chosen));
            used |= chosen;
            ++tot;
          }
        }
        assert(tot == 1);
      }
    assert(used == D);
    for (int x = 0; x < n; x++)
      for (int y = x; y < n; y++) {
        if (x != y && !(R & e[x][y]))
          continue;
        bool hitsAll = true;
        for (I a : V)
          if (!(a & ((1u << x) | (1u << y))))
            hitsAll = false;
        assert(!hitsAll);
      }
    ++hist[n3][1];
    return;
  }
  I common = 0, internal = 0;

  for (int x = 0; x < n; x++)
    if (!(V[i] >> x & 1)) {
      I m = V[i] & adj[x];
      if (cnt(m) == 3)
        common |= 1u << x;
      if (cnt(m) == 2)
        internal |= e[pos(m)][pos(m ^ lo(m))];
    }
  if (cnt(common) > 1 || (common && internal) || cnt(internal) > 1)
    return;
  if (!common) {
    // No internal tips permits an owner without pages.
    if (!internal)
      test(i + 1, R, forced, type3, budget);
    each(f, P[i]) if (!internal || lo(f) == internal)
        test(i + 1, R, forced | lo(f), type3, budget - 1);
  }
  bool good = true;
  for (int j = 0; j < 4; j++)
    if (i != j && (V[i] & V[j])) {
      I L = V[i] & ~V[j], M = V[j] & ~V[i];
      if ((adj[pos(L)] & M) && (adj[pos(L ^ lo(L))] & M))
        good = false;
    }
  if (good && !internal)
    test(i + 1, R, forced, type3 | (1u << i), budget);
}
void run(string name, initializer_list<string> a) {
  n = 0;
  int k = 0;
  for (int i = 0; i < 8; i++)
    for (int j = i + 1; j < 8; j++)
      e[i][j] = e[j][i] = 1u << k++;
  int s = 0;
  D = 0;
  for (auto t : a) {
    V[s] = P[s] = 0;
    for (char x : t) {
      int i = x - '0';
      n = max(n, i + 1);
      V[s] |= 1u << i;
      for (char y : t)
        P[s] |= e[i][y - '0'];
    }
    assert(!(D & P[s]));
    D |= P[s];
    s++;
  }
  I opt = 0;
  tri.clear();
  for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++) {
      opt |= e[i][j];
      for (int l = j + 1; l < n; l++)
        tri.push_back(e[i][j] | e[j][l] | e[i][l]);
    }
  opt ^= D;
  cout << name << " free " << cnt(opt) << endl;
  single = 0;
  for (auto &h : hist)
    h[0] = h[1] = 0;
  for (I R = opt;; R = (R - 1) & opt) {
    {
      for (int i = 0; i < n; i++) {
        adj[i] = 0;
        for (int j = 0; j < n; j++)
          if (e[i][j] & R)
            adj[i] |= 1u << j;
      }
      test(0, R, 0, 0, 8);
    }
    if (!R)
      break;
  }
  long total = 0, both = 0;
  for (auto &h : hist) {
    total += h[0];
    both += h[1];
  }
  cout << "assignments " << total << ", direct " << total - single - both
       << ", one " << single << ", two " << both << endl;
  assert(both == (name == "fan+3" ? 2 : 0));
}
int main() {
  run("diamond", {"012", "034", "135", "246"});
  run("tetra", {"012", "034", "135", "245"});
  run("fan+3", {"012", "034", "056", "135"});
  run("fan+2", {"012", "034", "056", "137"});
  cout << "PASS" << endl;
}
