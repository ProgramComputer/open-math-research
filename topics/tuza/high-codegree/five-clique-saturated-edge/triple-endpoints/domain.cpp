// A rooted exterior graph has at most seven vertices. The first p are the shared
// page vertices; missing private neighbors are represented by isolated vertices.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Mask = unsigned;
using Link = std::array<Mask,7>;
constexpr unsigned limit = 1u<<21;

int index(int a,int b){
    if(a<b)std::swap(a,b);
    return a*(a-1)/2+b;
}
Link graph(Mask mask){
    Link g{};
    for(int a=1;a<7;a++)for(int b=0;b<a;b++)if(mask>>index(a,b)&1){
        g[a]|=1u<<b;g[b]|=1u<<a;
    }
    return g;
}
bool permitted(const Link& g,int pages){
    for(int a=0;a<7;a++){
        if(std::popcount(g[a])>(a<pages?4:5))return false;
        if(pages==3){
            int twice=0;
            for(Mask n=g[a];n;n&=n-1)twice+=std::popcount(g[a]&g[std::countr_zero(n)]);
            if(twice>10)return false;
        }
    }
    return true;
}
// Adjacent transpositions generate all permutations inside each of the two parts.
struct Action {
    std::array<std::array<Mask,128>,3> chunks{};
    explicit Action(int swap_left){
        const int a=swap_left,b=a+1;
        auto perm=[&](int k){return k==a?b:(k==b?a:k);};
        for(int u=1;u<7;u++)for(int v=0;v<u;v++){
            int i=index(u,v),j=index(perm(u),perm(v));
            for(int chunk=0;chunk<128;chunk++)if(chunk>>(i%7)&1)
                chunks[i/7][chunk]|=1u<<j;
        }
    }
    Mask operator()(Mask g)const{return chunks[0][g&127]|chunks[1][(g>>7)&127]|chunks[2][g>>14];}
};
int main(int argc,char**argv){
    if(argc!=2)return 2;
    std::string type=argv[1];
    if(type!="hole"&&type!="full")return 2;
    int pages=type=="hole"?3:4;
    std::vector<Action> generators;
    for(int i=0;i<6;i++)if(i!=pages-1)generators.emplace_back(i);
    std::vector<bool> seen(limit);
    unsigned eligible=0,labelled=0,orbits=0,all=0;
    for(Mask input=0;input<limit;input++){
        if(seen[input])continue;
        std::vector<Mask> orbit{input};seen[input]=true;
        for(std::size_t k=0;k<orbit.size();k++)for(const auto& f:generators){
            auto next=f(orbit[k]);
            if(!seen[next]){seen[next]=true;orbit.push_back(next);}
        }
        orbits++;all+=orbit.size();
        if(!permitted(graph(input),pages))continue;
        eligible++;labelled+=orbit.size();
        std::cout<<input<<" "<<orbit.size()<<"\n";
    }
    if(all!=limit)return 1;
    std::cerr<<type<<" admissible "<<eligible<<" orbits, "<<labelled<<" labelled; raw "<<orbits<<" orbits, "<<all<<" labelled\n";
}
