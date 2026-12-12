// Check ordinary two-triangle claims by bipartite matching on distinguishable copies.
#include <array>
#include <bit>
#include <iostream>
#include <stdexcept>
#include <string>
using Mask = unsigned;
struct Demands {
    std::array<Mask, 22> choices{};
    std::array<int, 22> matched{};
    Mask visited{};
    int size = 0;
    bool augment(int r) {
        for (Mask k = choices[r] & ~visited; k; k &= k-1) {
            Mask one = k & -k;
            if (visited & one) continue;
            visited |= one;
            int t = std::countr_zero(one);
            if (matched[t] == -1 || augment(matched[t])) {
                matched[t] = r;
                return true;
            }
        }
        return false;
    }
    bool feasible() {
        matched.fill(-1);
        for (int r = 0; r < size; r++) {
            visited = 0;
            if (!augment(r)) return false;
        }
        return true;
    }
};
Mask weighted_roles(unsigned n, const std::array<Mask,11>& adj, const std::array<Mask,11>& meet) {
    Mask red = 0, possible = 0;
    for (unsigned x = 0; x < n; x++) {
        if (std::popcount(meet[x]) != 5) continue;
        red |= 1U<<x;
        if (std::popcount(adj[x]) != 5) continue;
        bool compatible = true;
        for (Mask t=adj[x]; t; t&=t-1) {
            int u = std::countr_zero(t);
            int d = std::popcount(adj[x]&adj[u]);
            if (d==0 || d>3) compatible=false;
        }
        if (compatible) possible |= 1U<<x;
    }
    if (!possible) return 0;
    Mask weak=0;
    for (Mask s=red; s; s=(s-1)&red) {
        Mask k = s & possible;
        if (!k) continue;
        Mask hits = 0;
        for (Mask v=s; v; v&=v-1) hits |= meet[std::countr_zero(v)];
        if (4*std::popcount(hits) < 8*std::popcount(s) + std::popcount(k)) weak |= k;
    }
    return weak;
}
int main(int argc, char** argv) {
    if (argc != 2) return 2;
    unsigned n = std::stoul(argv[1]);
    if (n > 11) return 2;
    unsigned long long total = 0, ordinary = 0, fail = 0;
    std::string line;
    while (std::getline(std::cin,line)) {
        if (line.empty() || unsigned(line[0]-63) != n) throw std::runtime_error("order mismatch");
        std::array<Mask,11> adj{}, meet{};
        unsigned q = 0;
        for (unsigned y = 0; y < n; y++) for (unsigned x = 0; x < y; x++,q++) {
            if ((line.at(1+q/6)-63) & (32U>>(q%6))) {
                adj[x] |= 1U<<y;
                adj[y] |= 1U<<x;
            }
        }
        ++total;
        Mask all = (1U<<n)-1;
        bool good = true;
        unsigned faces = 0;
        for (unsigned x = 0; x < n && good; x++) {
            if (std::popcount(adj[x]) < 2 || std::popcount(adj[x]) > 5)
                throw std::runtime_error("source degree bounds");
            for (Mask ys = adj[x] & (all<<(x+1)); ys && good; ys &= ys-1) {
                unsigned y = std::countr_zero(ys);
                for (Mask zs = adj[y] & adj[x] & (all<<(y+1)); zs && good; zs &= zs-1) {
                    unsigned z = std::countr_zero(zs);
                    if (faces >= 22) throw std::runtime_error("triangle bound");
                    Mask bit = 1U<<faces++;
                    for (unsigned v : {x,y,z}) {
                        meet[v] |= bit;
                        if (std::popcount(meet[v]) > 5) good = false;
                    }
                }
            }
        }
        if (!good) continue;
        ordinary++;
        Demands d;
        for (unsigned v = 0; v < n; v++) if (std::popcount(meet[v]) == 5) {
            d.choices[d.size++] = meet[v];
            d.choices[d.size++] = meet[v];
        }
        if (!d.feasible()) {
            std::cout << "B " << line << '\n';
            fail++;
        } else if (Mask w = weighted_roles(n,adj,meet)) {
            std::cout << "W " << line << ' ' << w << '\n';
        }
    }
    std::cerr << n << ' ' << total << ' ' << ordinary << ' ' << fail << '\n';
}
