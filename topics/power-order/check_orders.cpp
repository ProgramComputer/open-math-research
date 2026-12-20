// Unrestricted subset DP for the synthetic square-root benchmarks.
// Compare every alternative last job on each prefix of the proposed order.
// Requires a C++17 compiler with unsigned __int128.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using U = unsigned __int128;

static void require(bool test) {
    if (!test) throw std::runtime_error("invalid input or uncertified optimum");
}

// floor(2^48 sqrt(t)), t <= 2000
static U lower_root(unsigned t) {
    U r = 0;
    for (U bit = U(1) << 53; bit; bit >>= 1) {
        U candidate = r + bit;
        if (candidate * candidate <= (U(t) << 96)) r = candidate;
    }
    return r;
}

int main() {
    std::vector<U> root(2001);
    for (unsigned t = 0; t <= 2000; ++t) root[t] = lower_root(t);
    std::uint64_t states = 0;
    unsigned count = 0, n;
    while (std::cin >> n) {
        require(n == 12 || n == 20);
        std::vector<unsigned> p(n), w(n), order(n);
        for (unsigned j = 0; j < n; ++j) {
            require(bool(std::cin >> p[j] >> w[j]));
            require(1 <= p[j] && p[j] <= 100 && 1 <= w[j] && w[j] <= 80000000);
        }
        for (auto &j : order) require(bool(std::cin >> j) && j < n);

        const unsigned size = 1u << n;
        std::vector<U> lower(size);
        std::vector<unsigned> finish(size);
        for (unsigned m = 1; m < size; ++m) {
            finish[m] = finish[m & (m-1)] + p[__builtin_ctz(m)];
            U r = root[finish[m]], best = ~U(0);
            for (unsigned b = m; b; b &= b-1) {
                unsigned j = __builtin_ctz(b);
                best = std::min(best, lower[m ^ (1u << j)] + w[j] * r);
            }
            lower[m] = best;
        }

        unsigned mask = 0;
        U upper = 0;
        for (unsigned j : order) {
            unsigned earlier = mask;
            mask |= 1u << j;
            require(mask != earlier);
            U r = root[finish[mask]];
            upper += w[j] * (r+1);
            for (unsigned b = earlier; b; b &= b-1) {
                unsigned k = __builtin_ctz(b);
                require(upper < lower[mask ^ (1u << k)] + w[k] * r);
            }
        }
        states += size;
        ++count;
    }
    require(std::cin.eof() && count == 150 && states == 75ull * ((1u << 20) + (1u << 12)));
    std::cout << count << " unique optima certified over " << states
              << " unrestricted subsets\n";
}
