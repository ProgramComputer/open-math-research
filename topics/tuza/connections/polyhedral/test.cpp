#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using u = unsigned long long;
u ed[10][10], star[10], inside[512], boundary[512];
vector<u> tri;

// Search for disjoint triangles in increasing index order. A positive
// threshold need allows early return once that packing size is reached.
int match(u G, int start = 0, int need = 0) {
  int best = 0;
  for (int i = start; i < (int)tri.size(); i++) {
    u T = tri[i];
    if ((T & G) != T)
      continue;
    int k = 1 + match(G ^ T, i + 1, need - 1);
    best = max(best, k);
    if (best >= need && need > 0)
      return best;
  }
  return best;
}
bool cover(u G, int k) {
  if (k < 0)
    return false;
  for (u T : tri)
    if ((T & G) == T) {
      if (!k)
        return false;
      for (; T; T &= T - 1)
        if (cover(G ^ (T & -T), k - 1))
          return true;
      return false;
    }
  return true;
}
// The accumulated mask P records the edges of packed triangles, R the
// terminal stars. At a leaf test either the cover budget (type 0) or
// the stronger packing loss after removing used spokes (type 1).
bool coupled(u G, u P, u R, int k, int n, int start, int type) {
  if (!n) {
    u S = P & R;
    return type == 0 ? cover(G ^ S, 2 * k - __builtin_popcountll(S))
                     : match(G ^ S, 0, k - __builtin_popcountll(S) / 2 + 1) <=
                           k - __builtin_popcountll(S) / 2;
  }
  for (int i = start; i < (int)tri.size(); i++) {
    u T = tri[i];
    if (!(T & P) && coupled(G, P | T, R, k, n - 1, i + 1, type))
      return true;
  }
  return false;
}
int main() {
  for (int j = 0, k = 0; j < 9; j++)
    for (int i = 0; i < j; i++, k++)
      ed[i][j] = ed[j][i] = 1ULL << k, star[i] |= ed[i][j], star[j] |= ed[i][j];
  for (int S = 0; S < 512; S++)
    for (int i = 0; i < 9; i++)
      if ((S >> i) & 1)
        inside[S] |= boundary[S] & star[i], boundary[S] |= star[i];
  // The input consists of one order-nine graph6 string per line.
  string s;
  int num = 0, a = 0, b = 0;
  long cnt[5] = {}, fail[5][2] = {};
  while (cin >> s) {
    assert(s.size() == 7 && s[0] == 72);
    num++;
    u G = 0;
    for (int i = 0; i < 36; i++)
      if (((s[1 + i / 6] - 63) >> (5 - i % 6)) & 1)
        G |= 1ULL << i;
    tri.clear();
    u relevant = 0;
    for (int i = 0; i < 9; i++)
      for (int j = 0; j < i; j++)
        for (int k = 0; k < j; k++) {
          u T = ed[i][j] | ed[i][k] | ed[j][k];
          if ((G & T) == T)
            tri.push_back(T), relevant |= T;
        }
    if (G != relevant || !G)
      continue;
    a++;
    // A cover below twice this greedy lower bound excludes tightness.
    u P = 0;
    int lb = 0;
    for (u T : tri)
      if (!(T & P))
        P |= T, lb++;
    if (cover(G, 2 * lb - 1))
      continue;
    int k = match(G);
    if (cover(G, 2 * k - 1))
      continue;
    assert(cover(G, 2 * k));
    b++;
    for (int S = 1; S < 512; S++) {
      int z = __builtin_popcount(S);
      if (z > 4 || inside[S] & G)
        continue;
      cnt[z]++;
      for (int t = 0; t < 2; t++)
        if (!coupled(G, 0, boundary[S], k, k, 0, t)) {
          if (++fail[z][t] <= 4)
            cout << "fail " << s << " terminalmask=" << S << " nu=" << k
                 << " t=" << t << endl;
        }
    }
  }
  cout << "all=" << num << " triangle support=" << a << " tight=" << b << endl;
  for (int i = 1; i <= 4; i++)
    cout << "terminal count=" << i << " tests=" << cnt[i]
         << " failures=" << fail[i][0] << "," << fail[i][1] << endl;
  return 0;
  return 0;
}
