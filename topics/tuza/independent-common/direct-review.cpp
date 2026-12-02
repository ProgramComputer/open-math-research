// Independent generic partial-spoke optimization. Input: n,m, then m edges.
// Enumerates all edge-disjoint triangle families. No side matching states.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <unordered_map>
#include <utility>
#include <vector>
using Mask=std::uint64_t;
int pc(Mask m){return __builtin_popcountll(m);}
struct Triangle{std::array<int,3> vertices;std::array<int,3> edges;Mask used,targets,forced_hits;};
struct Optimum{int score=999;std::vector<int> packing;Mask forced=0,remaining=0;};
int main(){
 int n,m;std::cin>>n>>m;assert(n==18&&m<64);
 std::vector<std::pair<int,int>> edges(m);std::vector<std::vector<int>> index(n,std::vector<int>(n,-1));
 Mask spokes=0;int uv=-1;
 for(int i=0;i<m;++i){auto&[a,b]=edges[i];std::cin>>a>>b;assert(a<b&&index[a][b]<0);
  index[a][b]=index[b][a]=i;if(a<2)spokes|=Mask(1)<<i;if(a==0&&b==1)uv=i;}
 assert(uv>=0);
 std::vector<Triangle> triangles;
 for(int a=0;a<n;++a)for(int b=a+1;b<n;++b)for(int c=b+1;c<n;++c){
  if(index[a][b]<0||index[a][c]<0||index[b][c]<0)continue;
  assert(a<2);std::array<int,3> ee{index[a][b],index[a][c],index[b][c]};Mask used=0;
  for(int e:ee)used|=Mask(1)<<e;
  triangles.push_back({{a,b,c},ee,used,0,0});
 }assert(triangles.size()<64);
 std::vector<Mask> hit(m);
 for(unsigned t=0;t<triangles.size();++t)for(int e:triangles[t].edges)hit[e]|=Mask(1)<<t;
 for(auto&t:triangles)for(int e:t.edges){if(spokes&(Mask(1)<<e))t.targets|=hit[e];else t.forced_hits|=hit[e];}

 // Exact minimum edge hitting set on the supplied triangle subfamily,
 // forbidding uv. Superset edge-hit choices dominate subset choices.
 std::unordered_map<Mask,int> cache;
 auto cover=[&](auto&&self,Mask remaining)->int{
  if(!remaining)return 0;
  auto found=cache.find(remaining);if(found!=cache.end())return found->second;
  int selected=__builtin_ctzll(remaining);std::vector<Mask> options;
  for(int e:triangles[selected].edges)if(e!=uv)options.push_back(remaining&~hit[e]);
  std::sort(options.begin(),options.end());options.erase(std::unique(options.begin(),options.end()),options.end());
  int best=999;
  for(Mask next:options){bool dominated=false;
   for(Mask other:options)if(other!=next&&(other&next)==other){dominated=true;break;}
   if(!dominated)best=std::min(best,1+self(self,next));
  }
  assert(best<999);cache.emplace(remaining,best);return best;
 };
 std::array<Optimum,4> best;std::uint64_t packing_count=0;std::vector<int> packing;
 auto enumerate=[&](auto&&self,int start,Mask used,Mask target,Mask forced_hits)->void{
  if(!packing.empty()){
   ++packing_count;Mask forced=used&~spokes;bool core=bool(used&(Mask(1)<<uv));
   for(int selected=0;selected<2;++selected){Mask remaining=target&~forced_hits;
    if(selected)remaining&=~hit[uv];
    int value=pc(forced)+selected+cover(cover,remaining)-2*int(packing.size());
    int k=2*int(core)+selected;
    if(value<best[k].score)best[k]={value,packing,forced,remaining};
   }
  }
  for(int t=start;t<int(triangles.size());++t)if(!(used&triangles[t].used)){
   packing.push_back(t);self(self,t+1,used|triangles[t].used,target|triangles[t].targets,
                           forced_hits|triangles[t].forced_hits);packing.pop_back();
  }
 };enumerate(enumerate,0,0,0,0);
 auto cover_witness=[&](Mask remaining){Mask chosen=0;
  while(remaining){int t=__builtin_ctzll(remaining),value=cover(cover,remaining);bool found=false;
   for(int e:triangles[t].edges)if(e!=uv){Mask next=remaining&~hit[e];
    if(1+cover(cover,next)==value){chosen|=Mask(1)<<e;remaining=next;found=true;break;}}
   assert(found);
  }return chosen;
 };
 std::cout<<"{\"triangle_count\":"<<triangles.size()<<",\"nonempty_packings_checked\":"<<packing_count
 <<",\"hitting_set_cache_states\":"<<cache.size()<<",\"cases\":[";
 for(int k=0;k<4;++k){if(k)std::cout<<',';const auto&r=best[k];assert(r.score<999);
  Mask x=r.forced|cover_witness(r.remaining);if(k%2)x|=Mask(1)<<uv;
  std::cout<<"{\"core_packed\":"<<(k/2?"true":"false")<<",\"uv_selected\":"<<(k%2?"true":"false")
   <<",\"minimum_deficit\":"<<r.score<<",\"packing\":[";
  bool first=true;for(int t:r.packing){if(!first)std::cout<<',';first=false;auto v=triangles[t].vertices;
   std::cout<<'['<<v[0]<<','<<v[1]<<','<<v[2]<<']';}
  std::cout<<"],\"cover\":[";first=true;for(int e=0;e<m;++e)if(x&(Mask(1)<<e)){
   if(!first)std::cout<<',';first=false;std::cout<<'['<<edges[e].first<<','<<edges[e].second<<']';}
  std::cout<<"]}";
 }std::cout<<"]}\n";
}
