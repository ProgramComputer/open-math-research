// Enumerate indistinguishable outside-page slots one marked edge at a time.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using Bits=unsigned;
using Graph=std::array<Bits,24>;
using BlockList=std::vector<unsigned>;
using Marks=std::array<std::pair<int,int>,5>;
Bits one(int v){return 1U<<v;}
void add(Graph& g,int a,int b){g[a]|=one(b);g[b]|=one(a);}
int induced(const Graph& g,Bits m){
    int twice=0;
    for(auto s=m;s;s&=s-1)twice+=std::popcount(g[std::countr_zero(s)]&m);
    return twice/2;
}
int main(){
    std::string code;int weight;Marks marks{};
    while(std::cin>>code>>weight){
        for(auto& [a,b]:marks)std::cin>>a>>b;
        if(!std::cin)throw std::runtime_error("incomplete case");
        int n=code.front()-63;Graph initial{};int j=0;
        for(int b=1;b<n;b++)for(int a=0;a<b;a++,j++)
            if((code[1+j/6]-63)&(32>>(j%6)))add(initial,a,b);
        for(int a=0;a<n;a++)add(initial,a,n);
        std::array<Bits,5> touch{};
        std::array<int,5> count{};
        Graph marked{};Bits matched=0;
        for(int i=0;i<5;i++){
            auto [a,b]=marks[i];
            Bits old=initial[a]&initial[b]&~one(n);
            count[i]=4-std::popcount(old);
            if(count[i]<1||count[i]>2)throw std::runtime_error("wrong outside count");
            touch[i]=one(a)|one(b)|old;
            add(marked,a,b);matched|=one(a)|one(b);
        }
        std::array<Bits,32> nbr{};
        for(int u=1;u<32;u++)for(int i=0;i<5;i++)if(u&one(i))nbr[u]|=touch[i];
        auto feasible=[&](const BlockList& blocks){
            Graph g=initial;int v=n+1;
            for(auto markset:blocks){
                for(Bits m=nbr[markset];m;m&=m-1)add(g,std::countr_zero(m),v);
                v++;
            }
            for(int a=0;a<v;a++){
                if(std::popcount(g[a])>11)return false;
                for(auto bs=g[a]>>(a+1);bs;bs&=bs-1){
                    int b=a+1+std::countr_zero(bs);
                    auto c=g[a]&g[b];
                    if(std::popcount(c)>5)return false;
                    int k=induced(g,c);
                    if(k>6 || (k==6 && (matched&(one(a)|one(b))) && !(marked[a]&one(b))))return false;
                }
            }
            return true;
        };
        std::set<BlockList> live{{}};
        for(int i=0;i<5;i++){
            std::set<BlockList> next;
            for(const auto& blocks:live){
                int h=blocks.size();
                // Existing vertices are distinguishable by earlier roles. Distinct
                // new vertices are equivalent until this incidence is installed.
                for(int a=0;a<=h;a++){
                    if(count[i]==1){
                        BlockList newlist=blocks;
                        if(a==h)newlist.push_back(0);
                        newlist[a]|=one(i);std::sort(newlist.begin(),newlist.end());
                        if(!next.count(newlist)&&feasible(newlist))next.insert(newlist);
                    }else for(int b=a+1;b<=(a==h?h+1:h);b++){
                        BlockList newlist=blocks;
                        newlist.resize(std::max(h,b+1),0);
                        newlist[a]|=one(i);newlist[b]|=one(i);
                        std::sort(newlist.begin(),newlist.end());
                        if(!next.count(newlist)&&feasible(newlist))next.insert(newlist);
                    }
                }
            }
            live=std::move(next);
        }
        for(const auto& blocks:live){
            BlockList old;
            for(auto I:blocks)old.push_back(nbr[I]);
            std::sort(old.begin(),old.end());
            std::cout<<code<<" "<<weight;
            for(auto [a,b]:marks)std::cout<<" "<<a<<" "<<b;
            for(auto t:old)std::cout<<" "<<t;
            std::cout<<'\n';
        }
    }
}
