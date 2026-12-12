// Exact coverage of all labelled pivot links, without symmetry restrictions.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using Word = std::uint64_t;
struct Degree {
  unsigned mask, base;
};
int main() {
  unsigned n, d, count;
  while (std::cin >> n >> d >> count) {
    if (n > 30)
      return 1;
    std::vector<Degree> tests(d);
    for (auto &t : tests)
      std::cin >> t.base >> t.mask;
    const unsigned low = std::min(n, 6u), lowlim = (1u << low) - 1;
    const unsigned highlim = (1u << (n - low)) - 1;
    const Word all = low < 6 ? (Word(1) << (1u << low)) - 1 : ~Word(0);
    std::vector<std::array<Word, 26>> tables(d);
    for (unsigned t = 0; t < d; ++t)
      for (unsigned h = 0; h < 26; ++h)
        for (unsigned a = 0; a <= lowlim; ++a) {
          unsigned degree =
              tests[t].base + h + std::popcount(a & tests[t].mask);
          if (degree >= 2 && degree <= 5)
            tables[t][h] |= Word(1) << a;
        }
    std::vector<Word> pending(highlim + 1);
    unsigned long long admitted = 0;
    for (unsigned h = 0; h <= highlim; ++h) {
      Word allowed = all;
      for (unsigned t = 0; t < d && allowed; ++t)
        allowed &= tables[t][std::popcount(h & (tests[t].mask >> low))];
      pending[h] = allowed;
      admitted += std::popcount(allowed);
    }
    std::vector<std::pair<unsigned, unsigned>> clauses(count);
    for (auto &[a, b] : clauses)
      std::cin >> a >> b;
    std::array<std::array<Word, 64>, 64> low_clause{};
    for (unsigned a = 0; a <= lowlim; ++a)
      for (unsigned b = 0; b <= lowlim; ++b)
        if (!(a & b))
          for (unsigned p = 0; p <= lowlim; ++p)
            if ((p & a) == a && !(p & b))
              low_clause[a][b] |= Word(1) << p;
    std::sort(clauses.begin(), clauses.end(), [](auto x, auto y) {
      return std::popcount(x.first | x.second) <
             std::popcount(y.first | y.second);
    });
    for (auto [yes, no] : clauses) {
      Word low_hit = low_clause[yes & lowlim][no & lowlim];
      unsigned fixed = (yes >> low), free = highlim & ~((yes | no) >> low);
      for (unsigned h = free;; h = (h - 1) & free) {
        pending[fixed | h] &= ~low_hit;
        if (!h)
          break;
      }
    }
    unsigned long long uncovered = 0;
    std::vector<unsigned> examples;
    for (unsigned h = 0; h <= highlim; ++h) {
      auto w = pending[h];
      uncovered += std::popcount(w);
      while (w && examples.size() < 16) {
        examples.push_back((h << low) + std::countr_zero(w));
        w &= w - 1;
      }
    }
    std::cout << admitted << ' ' << uncovered;
    for (auto m : examples)
      std::cout << ' ' << m;
    std::cout << std::endl;
  }
}
