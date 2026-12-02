// Report the side-index pairs for which no supplied core choice covers the
// cost.
#include <array>
#include <iostream>
#include <vector>
int main() {
  int n, k;
  if (!(std::cin >> n >> k) || n < 1 || k < 1)
    return 1;
  std::vector<std::array<int, 3>> core(k);
  for (auto &[i, j, cost] : core)
    if (!(std::cin >> i >> j >> cost) || i < 0 || i >= 256 || j < 0 || j >= 256)
      return 1;
  std::vector<std::array<int, 256>> sides(n);
  for (auto &p : sides)
    for (int &x : p)
      if (!(std::cin >> x))
        return 1;
  for (int i = 0; i < n; ++i)
    for (int j = i; j < n; ++j) {
      bool reduced = false;
      for (auto [s, t, cost] : core) {
        if (sides[i][s] + sides[j][t] + cost <= 0) {
          reduced = true;
          break;
        }
      }
      if (!reduced)
        std::cout << i << ' ' << j << '\n';
    }
}
