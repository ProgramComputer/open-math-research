// Determine which ordered site pairs have no compatible checked core template.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

constexpr int boundaries = 1024;
constexpr int radius = 8;
constexpr int levels = 2 * radius + 1;
using Row = std::array<std::int8_t, boundaries>;

struct Core {
    int cost, left, right;
};

using TipOrder = std::array<int, 5>;
using BoundaryOrder = std::array<int, boundaries>;

BoundaryOrder relabel(const TipOrder &p) {
    TipOrder sorted = p;
    std::sort(sorted.begin(), sorted.end());
    if (sorted != TipOrder{0, 1, 2, 3, 4}) throw std::runtime_error("invalid tip permutation");
    std::array<int, 32> image{};
    for (int mask = 0; mask < 32; ++mask)
        for (int i = 0; i < 5; ++i)
            if ((mask >> i) & 1) image[mask] |= 1 << p[i];
    BoundaryOrder result{};
    for (int j = 0; j < boundaries; ++j) result[j] = 32 * image[j / 32] + image[j % 32];
    return result;
}

int main(int argc, char **argv) {
    if (argc != 4 && argc != 5) return 1;
    std::vector<BoundaryOrder> orders;
    if (argc == 5) {
        std::ifstream input(argv[4]);
        TipOrder p{};
        while (input >> p[0]) {
            for (int j = 1; j < 5; ++j)
                if (!(input >> p[j])) throw std::runtime_error("incomplete tip permutation");
            orders.push_back(relabel(p));
        }
        if (!input.eof() || orders.empty()) return 2;
    } else {
        orders = {relabel({0,1,2,3,4}), relabel({0,2,1,3,4})};
    }
    std::ifstream file;
    if (std::string(argv[1]) != "-") file.open(argv[1], std::ios::binary);
    std::istream &prices = std::string(argv[1]) == "-" ? std::cin : file;
    std::ifstream cores(argv[2]);
    std::ofstream exceptions(argv[3]);
    if (!prices || !cores || !exceptions) return 2;
    std::vector<Row> rows;
    Row row;
    while (prices.read(reinterpret_cast<char *>(row.data()), row.size())) {
        for (auto v : row)
            if (v < -radius || v > radius) throw std::runtime_error("price outside range");
        rows.push_back(row);
    }
    if (prices.gcount() || !prices.eof() || rows.empty()) return 3;
    std::vector<Core> options;
    for (Core c; cores >> c.cost >> c.left >> c.right;) {
        if (c.left < 0 || c.left >= boundaries || c.right < 0 || c.right >= boundaries)
            throw std::runtime_error("invalid boundary");
        options.push_back(c);
    }
    if (!cores.eof() || options.empty()) return 4;
    std::vector<Row> best(rows.size());
    for (size_t i = 0; i < rows.size(); ++i) {
        best[i].fill(100);
        for (const auto &c : options)
            best[i][c.right] = std::min<int>(best[i][c.right], c.cost + rows[i][c.left]);
    }
    std::uint64_t missed = 0;
    constexpr int chunk = 4096;
    for (size_t first = 0; first < rows.size(); first += chunk) {
        const size_t count = std::min<size_t>(chunk, rows.size() - first);
        const size_t width = orders.size() * count, words = (width + 63) / 64;
        // Each bit designates a right site with one of the allowed tip orders.
        std::vector<std::uint64_t> affordable(boundaries * levels * words);
        std::vector<int> cardinality(boundaries * levels);
        auto offset = [&](int j, int cutoff) { return (j * levels + cutoff + radius) * words; };
        for (int j = 0; j < boundaries; ++j) {
            for (size_t bit = 0; bit < width; ++bit) {
                auto cost = rows[first + bit / orders.size()][orders[bit % orders.size()][j]];
                affordable[offset(j, cost) + bit / 64] |= UINT64_C(1) << (bit % 64);
            }
            for (int c = -radius; c <= radius; ++c) {
                size_t index = offset(j, c);
                for (size_t w = 0; w < words; ++w) {
                    if (c > -radius) affordable[index + w] |= affordable[index + w - words];
                    cardinality[index / words] += std::popcount(affordable[index + w]);
                }
            }
        }
        std::vector<std::uint64_t> remaining(words);
        std::vector<std::pair<int, size_t>> order;
        for (size_t left = 0; left < rows.size(); ++left) {
            order.clear();
            bool full = false;
            for (int j = 0; j < boundaries; ++j) {
                const int limit = std::min(radius, -int(best[left][j]));
                if (limit < -radius) continue;
                const size_t index = offset(j, limit);
                const int hits = cardinality[index / words];
                if (size_t(hits) == width) { full = true; break; }
                if (hits) order.emplace_back(-hits, index);
            }
            if (full) continue;
            std::sort(order.begin(), order.end());
            std::fill(remaining.begin(), remaining.end(), ~UINT64_C(0));
            if (width % 64) remaining.back() = (UINT64_C(1) << (width % 64)) - 1;
            for (auto [negative_hits, index] : order) {
                std::uint64_t anyone = 0;
                for (size_t w = 0; w < words; ++w) {
                    remaining[w] &= ~affordable[index + w];
                    anyone |= remaining[w];
                }
                if (!anyone) break;
            }
            for (size_t w = 0; w < words; ++w)
                for (auto bits = remaining[w]; bits; bits &= bits - 1) {
                    const size_t bit = 64 * w + std::countr_zero(bits);
                    exceptions << left << ' ' << first + bit / orders.size() << ' ' << bit % orders.size() << '\n';
                    ++missed;
                }
        }
    }
    if (!exceptions) return 5;
    std::cout << "ordered configurations " << orders.size() * std::uint64_t(rows.size()) * rows.size()
              << ", without a template " << missed << '\n';
}
