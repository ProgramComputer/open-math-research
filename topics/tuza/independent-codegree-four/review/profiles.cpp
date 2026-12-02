// Fresh matching-first partial-spoke profiles. No producer code imports.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>
using Mask=std::uint32_t;
struct Packing{Mask used;int size;};
int pc(Mask m){return __builtin_popcount(m);}
int main(){std::string s;int root,allow_triangles;
 while(std::cin>>s>>root>>allow_triangles){int n=s[0]-63;std::vector<Mask>link(n);int bit=0;
  for(int b=1;b<n;++b)for(int a=0;a<b;++a,++bit)if((s[1+bit/6]-63)>>(5-bit%6)&1){link[a]|=1u<<b;link[b]|=1u<<a;}
  std::vector<int>priv,common;for(int v=0;v<n;++v)if(v!=root)((link[root]>>v&1)?common:priv).push_back(v);
  int np=priv.size(),degree=common.size(),d=n-1;assert(degree>=2&&degree<=4&&d<=10);
  bool independent=true;for(int v:common)if(link[v]&link[root])independent=false;
  std::array<int,64>cost;cost.fill(99);std::set<std::pair<int,int>>zeros;
  if(independent){
   std::vector<int>vertices=priv;vertices.insert(vertices.end(),common.begin(),common.end());
   std::vector<std::pair<int,int>>edges;std::vector<std::vector<int>>index(d,std::vector<int>(d,-1));
   for(int a=0;a<d;++a)for(int b=a+1;b<d;++b)if(link[vertices[a]]>>vertices[b]&1){index[a][b]=index[b][a]=edges.size();edges.push_back({a,b});}
   assert(edges.size()<32);std::vector<Mask>triangles;
   if(allow_triangles)for(int a=0;a<d;++a)for(int b=a+1;b<d;++b)for(int c=b+1;c<d;++c)
    if(index[a][b]>=0&&index[a][c]>=0&&index[b][c]>=0)triangles.push_back((1u<<index[a][b])|(1u<<index[a][c])|(1u<<index[b][c]));
   std::vector<Packing>packs{{0,0}};std::set<Mask>seen{0};
   for(Mask triangle:triangles){int old=packs.size();for(int i=0;i<old;++i)if(!(packs[i].used&triangle)){
    Mask used=packs[i].used|triangle;if(seen.insert(used).second)packs.push_back({used,packs[i].size+1});}}
   for(auto pack:packs){std::vector<Mask>adj(d);std::array<Mask,4>incident{};
    for(unsigned i=0;i<edges.size();++i)if(!(pack.used&(1u<<i))){auto[a,b]=edges[i];adj[a]|=1u<<b;adj[b]|=1u<<a;
     if(a>=np)incident[a-np]|=1u<<i;if(b>=np)incident[b-np]|=1u<<i;}
    std::vector<Mask>exposed(1u<<d);std::vector<int>card(1u<<d);
    for(Mask q=0;q<(1u<<d);++q){card[q]=pc(q);for(unsigned i=0;i<edges.size();++i)if(!(pack.used&(1u<<i))){auto[a,b]=edges[i];
     if(!(q&((1u<<a)|(1u<<b))))exposed[q]|=1u<<i;}}
    auto visit=[&](auto&&self,Mask available,Mask occupied,Mask matching,int size)->void{
     if(!available){Mask relevant=0;
      for(unsigned i=0;i<edges.size();++i)if(!((pack.used|matching)&(1u<<i))){auto[a,b]=edges[i];
       if(occupied&((1u<<a)|(1u<<b)))relevant|=1u<<i;}
      for(Mask q=0;q<(1u<<d);++q)if(!(exposed[q]&relevant)){
       int delta=pack.size+card[q]-size;Mask active=occupied&~q;int r=active>>np,Q=q>>np;
       // Negative delta is itself a one-center certificate after selecting
       // the omitted root spoke; an active zero with r=0 needs no such edge.
       assert(delta>=0);assert(delta||!active||r);
       if(delta==0&&active)zeros.insert({r,Q});
       for(int c=0;c<degree;++c)if(!(occupied&(1u<<(np+c)))&&!(exposed[q]&incident[c]))
        cost[16*c+Q]=std::min(cost[16*c+Q],delta);
      }return;
     }
     int v=__builtin_ctz(available);Mask rest=available^(1u<<v);
     self(self,rest,occupied,matching,size);
     for(Mask nb=adj[v]&rest;nb;nb&=nb-1){Mask wb=nb&-nb;int w=__builtin_ctz(wb);
      self(self,rest^wb,occupied|(1u<<v)|wb,matching|(1u<<index[v][w]),size+1);}
    };visit(visit,(1u<<d)-1,0,0,0);
   }
  }
  std::cout<<s<<' '<<root<<' '<<degree<<' '<<independent;
  for(int v:cost)std::cout<<' '<<v;std::cout<<' '<<zeros.size();for(auto[r,Q]:zeros)std::cout<<' '<<r<<' '<<Q;std::cout<<'\n';
 }
}
