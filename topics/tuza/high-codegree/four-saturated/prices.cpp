#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using B = unsigned;
using G = array<B, 7>;
int n, N;
G forbid;
int8_t ans[16384];
inline int pop(B x) { return popcount(x); }
inline int first(B x) { return countr_zero(x); }
void dfs(const G &g, int k, int from) {
  // Maximum matching on every induced subset, excluding the shared rims.
  unsigned char mat[128] = {};
  for (B z = 1; z < 128; z++) {
    int v = first(z);
    B w = z & (z - 1);
    mat[z] = mat[w];
    for (B u = w & g[v] & ~forbid[v]; u; u &= u - 1)
      mat[z] = max(int(mat[z]), 1 + mat[w ^ (u & -u)]);
  }
  // Fix all spokes bought. An unpaid vertex must be isolated among unpaid
  // vertices, except that we can use both ends of an isolated edge.
  for (B s = 0; s < 128; s++) {
    B a = 127 ^ s;
    int base = k + pop(s);
    B free = s;
    for (B z = a; z; z &= z - 1) {
      int v = first(z);
      B ns = a & g[v];
      if (!ns)
        free |= 1u << v;
      else if (has_single_bit(ns) && ns < (1u << v) && !(ns & forbid[v]) &&
               (a & g[first(ns)]) == (1u << v))
        base--;
    }
    B mask = free & (N - 1);
    for (B o = mask;; o = (o - 1) & mask) {
      int ind = o * N + (s & (N - 1));
      ans[ind] = min(int(ans[ind]), base - mat[free ^ o]);
      if (!o)
        break;
    }
  }
  // Branch on the next additional exterior triangle in increasing order.
  for (int i = 2; i < 7; i++)
    for (int j = 1; j < i; j++)
      if (((g[i] & ~forbid[i]) >> j) & 1) {
        B z = g[i] & g[j] & ~forbid[i] & ~forbid[j] & ((1u << j) - 1);
        for (; z; z &= z - 1) {
          int h = first(z), id = i * 49 + j * 7 + h;
          if (id < from)
            continue;
          G r = g;
          r[i] ^= (1u << j) | (1u << h);
          r[j] ^= (1u << i) | (1u << h);
          r[h] ^= (1u << i) | (1u << j);
          dfs(r, k + 1, id + 1);
        }
      }
}
int main(int argc, char **argv) {
  n = argc - 1;
  N = 1 << n;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++)
      if (i != j && (stoi(argv[i + 1]) & stoi(argv[j + 1])))
        forbid[i] |= 1u << j;
  unsigned m, orb;
  while (cin >> m >> orb) {
    G g{};
    for (int i = 0, t = 0; i < 7; i++)
      for (int j = 0; j < i; j++, t++)
        if ((m >> t) & 1) {
          g[i] |= 1u << j;
          g[j] |= 1u << i;
        }
    fill(ans, ans + N * N, 10);
    dfs(g, 0, 0);
    // Downward minimum over supersets of the prepaid spokes.
    for (int step = 1; step < N; step *= 2)
      for (int i = 0; i < N * N; i += 2 * step)
        for (int j = 0; j < step; j++)
          ans[i + j] = min(ans[i + j], ans[i + j + step]);
    for (int i = 0; i < N * N; i++)
      ans[i] -= pop(i & (N - 1));
    cout.write((char *)ans, N * N);
  }
}
