// Vertex-subset implementation of seven-vertex wing costs.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <vector>
#include <fstream>
#include <cassert>
using Graph=std::array<unsigned,7>;
using Triangle=std::array<int,3>;
int pc(unsigned m){return std::popcount(m);}
int first(unsigned m){return std::countr_zero(m);}

struct Exact {
    std::array<std::array<int,128>,16> best;
    std::vector<Triangle> outer;
    Exact(const Graph& g){
        for(auto& row:best)row.fill(128);
        for(int i=0;i<7;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)
            if((g[i]>>j&1)&&(g[i]>>k&1)&&(g[j]>>k&1))outer.push_back({i,j,k});
        examine(g,0,0);
    }
    void examine(const Graph& g,int start,int triangle_number){
        // Maximum matching in all induced subgraphs of the remaining rims.
        std::array<int,128> matching{};
        for(unsigned mask=1;mask<128;mask++){
            const int v=first(mask);const auto rest=mask&(mask-1);
            int maximum=matching[rest];
            for(auto n=g[v]&rest;n;n&=n-1)
                maximum=std::max(maximum,1+matching[rest^(n&-n)]);
            matching[mask]=maximum;
        }
        for(unsigned paid=0;paid<128;paid++){
            const unsigned unpaid=127^paid;
            unsigned free=paid;std::array<unsigned,7> res{};
            for(int v=0;v<7;v++){
                if((unpaid>>v&1)==0)continue;
                res[v]=g[v]&unpaid;
                if(res[v]==0)free|=1u<<v;
            }
            std::vector<unsigned> isolated_pairs;
            for(int v=0;v<7;v++)if(pc(res[v])==1){
                int u=first(res[v]);
                if(u>v && pc(res[u])==1)isolated_pairs.push_back(res[v]|(1u<<v));
            }
            for(unsigned blocked=0;blocked<16;blocked++){
                // An occupied boundary spoke cannot use a matching edge.
                if(blocked&~free)continue;
                int used=matching[free&~blocked];
                for(auto edge:isolated_pairs)if(!(edge&blocked))used++;
                auto &entry=best[blocked][paid];
                entry=std::min(entry,pc(paid)+triangle_number-used);
            }
        }
        for(int i=start;i<(int)outer.size();i++){
            auto [a,b,c]=outer[i];
            if(!(g[a]>>b&1)||!(g[a]>>c&1)||!(g[b]>>c&1))continue;
            auto h=g;
            h[a]^=(1u<<b)|(1u<<c);h[b]^=(1u<<c)|(1u<<a);h[c]^=(1u<<a)|(1u<<b);
            examine(h,i+1,triangle_number+1);
        }
    }
    int price(unsigned blocked,unsigned prepaid)const{
        int value=128;
        for(unsigned paid=0;paid<128;paid++)if((paid&prepaid)==prepaid)
            value=std::min(value,best[blocked][paid]-pc(prepaid));
        return value;
    }
};
int main(int argc,char**argv){
    assert(argc==2);std::ifstream in(argv[1]);std::vector<int> columns;int value;while(in>>value)columns.push_back(value);
    assert(!columns.empty());
    int code,orbit;
    while(std::cin>>code>>orbit){
        Graph g{};for(int a=0,k=0;a<7;a++)for(int b=0;b<a;b++,k++)
            if(code>>k&1){g[a]|=1u<<b;g[b]|=1u<<a;}
        Exact q(g);std::cout<<code<<" "<<orbit;
        for(int j:columns)std::cout<<" "<<q.price(j/16,j%16);
        std::cout<<"\n";
    }
}
