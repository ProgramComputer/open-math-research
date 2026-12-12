// Keep degree-bounded unmatched links with a potential five-edge marking and
// without a reduction of the form "match rim edges, cover all remaining rims".
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

namespace {
using Mask = unsigned;
using Graph = std::array<Mask, 11>;

bool has_matching(const Graph& graph, Mask available, unsigned needed) {
    if (needed == 0) return true;
    if (std::popcount(available) < 2 * needed) return false;
    unsigned v = std::countr_zero(available);
    Mask rest = available ^ (1U << v);
    for (Mask options = rest & graph[v]; options; options &= options-1) {
        Mask neighbor = options & -options;
        if (has_matching(graph, rest ^ neighbor, needed-1)) return true;
    }
    return has_matching(graph, rest, needed);
}

bool cone_reduces(const Graph& graph, unsigned n) {
    Mask all = (1U << n)-1;
    for (Mask s = all; s; s = (s-1) & all) {
        unsigned selected_spokes = n-std::popcount(s);
        if (2*selected_spokes > n) continue;
        Mask used = 0;
        bool induced_matching = true;
        for (Mask vs = s; vs; vs &= vs-1) {
            unsigned v = std::countr_zero(vs);
            Mask ns = s & graph[v];
            if (std::popcount(ns) > 1) {
                induced_matching = false;
                break;
            }
            if (ns) used |= 1U << v;
        }
        if (induced_matching) {
            unsigned already_matched = std::popcount(used)/2;
            if (already_matched >= selected_spokes ||
                has_matching(graph, all ^ used, selected_spokes-already_matched)) return true;
        }
    }
    return false;
}

Graph decode(const std::string& code, unsigned n) {
    if (code.size() != 1+(n*(n-1)/2+5)/6 || code[0] != char(63+n))
        throw std::runtime_error("incorrect graph6 order or length");
    Graph g{};
    unsigned bit = 0;
    for (unsigned v = 0; v < n; ++v)
        for (unsigned u = 0; u < v; ++u, ++bit) {
            unsigned payload = unsigned(code[1+bit/6])-63;
            if (payload >= 64) throw std::runtime_error("invalid graph6 character");
            if (payload & (32U >> (bit%6))) {
                g[u] |= 1U << v;
                g[v] |= 1U << u;
            }
        }
    return g;
}

bool ordinary_link(const Graph& g, unsigned n) {
    for (unsigned v = 0; v < n; ++v) {
        int degree = std::popcount(g[v]);
        if (degree<2 || degree>5) throw std::runtime_error("degree outside domain");
        unsigned twice_triangles = 0;
        for (Mask ns = g[v]; ns; ns &= ns-1)
            twice_triangles += std::popcount(g[std::countr_zero(ns)] & g[v]);
        if (twice_triangles>10) return false;
    }
    return true;
}

Graph possible_marks(const Graph& g, unsigned n) {
    Graph allowed{};
    for (unsigned v = 0; v < n; ++v)
        for (Mask ns = g[v] & (~0U << (v+1)); ns; ns &= ns-1) {
            unsigned u = std::countr_zero(ns);
            Mask common = g[v] & g[u];
            unsigned k = std::popcount(common);
            if (k!=2 && k!=3) continue;
            bool independent = true;
            for (Mask ws = common; ws; ws &= ws-1)
                if (g[std::countr_zero(ws)] & common) {
                    independent = false;
                    break;
                }
            if (independent) {
                allowed[u] |= 1U << v;
                allowed[v] |= 1U << u;
            }
        }
    return allowed;
}
} // namespace

int main(int argc, char** argv) {
    const bool all_ordinary = argc == 3 && std::string(argv[2]) == "--all-ordinary";
    if (argc != 2 && !all_ordinary) return 2;
    unsigned n = std::stoul(argv[1]);
    if (n != 10 && n != 11) return 2;
    Mask all = (1U << n)-1;
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::uint64_t total = 0, ordinary = 0, marked = 0, reduced = 0;
    std::string code;
    while (std::getline(std::cin, code)) {
        ++total;
        Graph g = decode(code,n);
        if (!ordinary_link(g,n)) continue;
        ++ordinary;
        if (!has_matching(possible_marks(g,n),all,5)) continue;
        ++marked;
        if (!all_ordinary && cone_reduces(g,n)) {
            ++reduced;
            continue;
        }
        std::cout << code << '\n';
    }
    if (!std::cin.eof()) throw std::runtime_error("input read failure");
    std::cerr << n << " generated " << total << " ordinary " << ordinary << " eligible "
              << marked << " single-reduced " << reduced << " candidates " << marked-reduced << '\n';
}
