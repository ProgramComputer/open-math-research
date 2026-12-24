#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
int main(int argc, char **argv) {
  int n = std::stoi(argv[1]), k = std::stoi(argv[2]);
  std::vector<int8_t> q(size_t(n) * k);
  std::cin.read((char *)q.data(), q.size());
  if (!std::cin)
    return 1;
  // A dominating row has at least as large a sum. Equal sums permit only
  // duplicates.
  std::vector<int> order(n), sum(n);
  std::iota(order.begin(), order.end(), 0);
  for (int i = 0; i < n; i++)
    sum[i] = std::accumulate(q.data() + i * k, q.data() + (i + 1) * k, 0);
  std::stable_sort(order.begin(), order.end(),
                   [&](int a, int b) { return sum[a] > sum[b]; });
  std::vector<int> out;
  for (int j : order) {
    bool add = true;
    const auto b = q.data() + j * k;
    for (int i : out) {
      const auto a = q.data() + i * k;
      int x = 0;
      while (x < k && b[x] <= a[x])
        x++;
      if (x == k) {
        add = false;
        break;
      }
    }
    if (add)
      out.push_back(j);
  }
  for (int i : out)
    std::cout << i << " ";
}
