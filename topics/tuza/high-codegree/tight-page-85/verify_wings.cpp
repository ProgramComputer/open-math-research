#include "wing.hpp"
#include <bitset>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using Roots = std::bitset<515>;
struct Choice {
    unsigned occupied, selected;
    int deficit;
    Roots roots;
};

void verify_pivots(unsigned cross) {
    std::map<std::tuple<unsigned,unsigned,int>,Roots> groups;
    unsigned count;
    std::cin >> count;
    if (count != Roots{}.size() || cross > 1) throw std::runtime_error("wrong pivot domain");
    for (unsigned row = 0; row < count; ++row) {
        unsigned alternatives;
        std::cin >> alternatives;
        for (unsigned j = 0; j < alternatives; ++j) {
            unsigned b, f;
            int d;
            std::cin >> b >> f >> d;
            if (b >= 32 || f >= 32) throw std::runtime_error("bad spoke masks");
            groups[{b,f,d}].set(row);
        }
    }
    if (!std::cin) throw std::runtime_error("truncated signatures");
    std::vector<Choice> choices;
    for (const auto& [signature,roots] : groups) {
        auto [b,f,d] = signature;
        choices.push_back({b,f,d,roots});
    }
    std::sort(choices.begin(),choices.end(),[](const Choice& a,const Choice& b){
        return a.roots.count() > b.roots.count();
    });

    // The old degrees in the hub link correspond to D1,D2,D3,p,q.
    const std::array<unsigned,5> old_degrees = {3,3,2,1+cross,3+cross};
    std::array<unsigned,4> row{};
    int total = 0;
    for (row[0]=0; row[0]<32; ++row[0]) for (row[1]=row[0]; row[1]<32; ++row[1])
    for (row[2]=row[1]; row[2]<32; ++row[2]) for (row[3]=row[2]; row[3]<32; ++row[3]) {
        bool legal = true;
        unsigned base = 0;
        for (unsigned i=0; i<4; ++i) base |= row[i] << (5*i);
        for (unsigned j=0; j<5; ++j) {
            unsigned degree = old_degrees[j];
            for (unsigned mask : row) degree += (mask >> j) & 1u;
            if (degree < 2 || degree > 5) legal = false;
        }
        if (!legal) continue;
        for (unsigned internal=0; internal<64; ++internal) {
            Wing wing(base | (internal << 20));
            if (!wing.legal_private_degrees()) continue;
            ++total;
            Roots missing;
            missing.set();
            for (const Choice& c : choices) {
                if ((missing & c.roots).none()) continue;
                if (wing.price(c.occupied,c.selected) + c.deficit <= 0) {
                    missing &= ~c.roots;
                    if (missing.none()) break;
                }
            }
            if (missing.any()) throw std::runtime_error("a pivot completion lacks a reduction");
        }
    }
    if (total != (cross ? 240438 : 492028)) throw std::runtime_error("unexpected completion count");
    std::cout << total << " pivot completions for all " << count << " rootings, cross edge " << cross << '\n';
}

int main(int argc,char** argv) {
    if (argc == 2 && std::string(argv[1]) == "prices") {
        unsigned code;
        while (std::cin >> code) {
            Wing wing(code);
            for (unsigned b=0; b<32; ++b) for (unsigned f=0; f<32; ++f)
                std::cout << wing.price(b,f) << (b==31 && f==31 ? '\n' : ' ');
        }
        return std::cin.eof() ? 0 : 1;
    }
    if (argc != 3 || std::string(argv[1]) != "pivots") return 2;
    verify_pivots(std::stoul(argv[2]));
}
