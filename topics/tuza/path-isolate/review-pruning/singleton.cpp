// Independent matching-first test of augmented partial one-center reductions.
// Input: n and graph6. Output certificates for removed graphs, retained records.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using EMask=std::uint32_t;
using TMask=std::uint64_t;
struct Packing{EMask removed;TMask triangles;int size;};
int main(){int n;std::string g6;
 while(std::cin>>n>>g6){
  assert(n>=5&&n<=11&&g6[0]-63==n);std::vector<std::pair<int,int>>edges;
  std::array<std::array<int,11>,11>index;for(auto&r:index)r.fill(-1);
  int pos=0;for(int b=1;b<n;++b)for(int a=0;a<b;++a,++pos)
   if((g6[1+pos/6]-63)>>(5-pos%6)&1)edges.push_back({a,b});
  std::sort(edges.begin(),edges.end());assert(edges.size()<32);
  std::array<EMask,11>incident{};
  for(unsigned i=0;i<edges.size();++i){auto[a,b]=edges[i];index[a][b]=index[b][a]=i;incident[a]|=1u<<i;incident[b]|=1u<<i;}
  std::vector<EMask>triangles;
  for(int a=0;a<n;++a)for(int b=a+1;b<n;++b)for(int c=b+1;c<n;++c)
   if(index[a][b]>=0&&index[a][c]>=0&&index[b][c]>=0)
    triangles.push_back((1u<<index[a][b])|(1u<<index[a][c])|(1u<<index[b][c]));
  assert(triangles.size()<64);
  std::vector<Packing>packings{{0,0,0}};std::set<EMask>seen{0};
  for(unsigned t=0;t<triangles.size();++t){auto size=packings.size();for(unsigned i=0;i<size;++i)
   if(!(packings[i].removed&triangles[t])){EMask used=packings[i].removed|triangles[t];
    if(seen.insert(used).second)packings.push_back({used,packings[i].triangles|(TMask(1)<<t),packings[i].size+1});}}
  std::sort(packings.begin(),packings.end(),[](auto&a,auto&b){return a.size<b.size;});
  constexpr unsigned failure=~0u;std::unordered_map<std::uint64_t,unsigned>cache;
  auto cover=[&](auto&&self,EMask remaining,int budget)->unsigned{
   if(!remaining)return 0;if(budget<=0)return failure;
   auto key=(std::uint64_t(remaining)<<4)|unsigned(budget);auto f=cache.find(key);if(f!=cache.end())return f->second;
   auto[a,b]=edges[__builtin_ctz(remaining)];unsigned result=failure;
   for(int v:{a,b}){unsigned q=self(self,remaining&~incident[v],budget-1);if(q!=failure){result=q|(1u<<v);break;}}
   cache.emplace(key,result);return result;
  };
  bool found=false;Packing chosen{};EMask matching=0;unsigned qq=0;
  for(const auto&p:packings){
   std::array<unsigned,11>adj{};for(unsigned i=0;i<edges.size();++i)if(!(p.removed&(1u<<i))){auto[a,b]=edges[i];adj[a]|=1u<<b;adj[b]|=1u<<a;}
   auto visit=[&](auto&&self,unsigned available,unsigned occupied,EMask used,int size)->bool{
    if(!available){if(!size||size<p.size)return false;EMask relevant=0;
     for(unsigned i=0;i<edges.size();++i)if(!((p.removed|used)&(1u<<i))){auto[a,b]=edges[i];
      if(occupied&((1u<<a)|(1u<<b)))relevant|=1u<<i;}
     unsigned q=cover(cover,relevant,size-p.size);if(q==failure)return false;
     chosen=p;matching=used;qq=q;return true;
    }
    int v=__builtin_ctz(available);unsigned rest=available^(1u<<v);
    for(unsigned options=adj[v]&rest;options;options&=options-1){unsigned wb=options&-options;int w=__builtin_ctz(wb);
     if(self(self,rest^wb,occupied|(1u<<v)|wb,used|(1u<<index[v][w]),size+1))return true;}
    return self(self,rest,occupied,used,size);
   };
   if(visit(visit,(1u<<n)-1,0,0,0)){found=true;break;}
  }
  if(found)std::cout<<"P "<<n<<' '<<g6<<' '<<chosen.triangles<<' '<<matching<<' '<<qq<<'\n';
  else std::cout<<"R "<<n<<' '<<g6<<'\n';
 }
}
