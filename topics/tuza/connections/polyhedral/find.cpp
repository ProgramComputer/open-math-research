// Share the bit masks and exact packing and cover recursions with test.cpp.
#define main census
#include "test.cpp"
#undef main
int main() {
  for (int j = 0, k = 0; j < 9; j++)
    for (int i = 0; i < j; i++, k++)
      ed[i][j] = ed[j][i] = 1ULL << k, star[i] |= ed[i][j], star[j] |= ed[i][j];
  string s;
  int best = 999;
  while (cin >> s) {
    assert(s.size() == 7 && s[0] == 72);
    u G = 0;
    for (int i = 0; i < 36; i++)
      if (((s[1 + i / 6] - 63) >> (5 - i % 6)) & 1)
        G |= 1ULL << i;
    if (!G || __builtin_popcountll(G) >= best)
      continue;
    tri.clear();
    u relevant = 0;
    for (int i = 0; i < 9; i++)
      for (int j = 0; j < i; j++)
        for (int k = 0; k < j; k++) {
          u T = ed[i][j] | ed[i][k] | ed[j][k];
          if ((G & T) == T)
            tri.push_back(T), relevant |= T;
        }
    if (G != relevant)
      continue;
    // Before trying terminals, screen the original graph for triangle
    // prescription and single-edge avoidance by maximum packings.
    int k = match(G);
    bool ok = true;
    for (u T : tri)
      if (match(G ^ T, 0, k - 1) < k - 1) {
        ok = false;
        break;
      }
    if (!ok)
      continue;
    for (u S = G; S; S &= S - 1)
      if (match(G ^ (S & -S), 0, k) < k) {
        ok = false;
        break;
      }
    if (!ok)
      continue;
    for (int i = 0; i < 9; i++)
      for (int j = 0; j < i; j++)
        if (!(G & ed[i][j])) {
          // Each common tip must force a drop in packing number when both
          // spokes are deleted. Repeat both screens in every smaller graph.
          bool all = true;
          int nb = 0;
          for (int z = 0; z < 9; z++)
            if (G & ed[i][z] && G & ed[j][z]) {
              nb++;
              u F = G ^ ed[i][z] ^ ed[j][z];
              if (match(F, 0, k) == k) {
                all = false;
                break;
              }
              for (u S = F; S; S &= S - 1)
                if (match(F ^ (S & -S), 0, k - 1) < k - 1) {
                  all = false;
                  break;
                }
              for (u T : tri)
                if ((T & F) == T && match(F ^ T, 0, k - 2) < k - 2) {
                  all = false;
                  break;
                }
            }
          if (all && nb >= 2) {
            // Restoring the missing edge should raise the cover number.
            int tau = 0;
            while (!cover(G, tau))
              tau++;
            int m = tri.size();
            for (int z = 0; z < 9; z++)
              if (G & ed[i][z] && G & ed[j][z])
                tri.push_back(ed[i][z] | ed[j][z] | ed[i][j]);
            bool ok2 = !cover(G | ed[i][j], tau);
            tri.resize(m);
            if (!ok2)
              continue;
            cout << s << " " << k << " " << tau << " terminals " << i << ","
                 << j << " common neighbors " << nb << " edges: ";
            for (int a = 0; a < 9; a++)
              for (int b = 0; b < a; b++)
                if (G & ed[a][b])
                  cout << b << a << " ";
            cout << endl;
            best = __builtin_popcountll(G);
            goto next;
          }
        }
  next:;
  }
}
