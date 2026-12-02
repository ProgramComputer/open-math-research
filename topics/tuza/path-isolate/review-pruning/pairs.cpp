// Independent P3 side profiles and pair supports. Matching-first profiles with exact private
// vertex covers, not the producer's fixed-Q maximum-matching extension.
#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <utility>
#include <vector>
using Profile=std::array<int,256>;
using Contacts=std::array<int,4>;
int pc(int x){return __builtin_popcount((unsigned)x);}
struct Graph {
 int n;std::vector<std::pair<int,int>> edges;
 std::map<int,std::vector<int>> cache;
 const std::vector<int>& covers(int removed){
  auto found=cache.find(removed);if(found!=cache.end())return found->second;
  std::vector<int> cost(1<<n,99);
  for(int q=0;q<(1<<n);++q){bool good=true;
   for(unsigned i=0;i<edges.size();++i){auto[a,b]=edges[i];
    if(!(removed&(1<<i))&&!(q&(1<<a))&&!(q&(1<<b))){good=false;break;}}
   if(good)cost[q]=pc(q);
  }
  for(int v=0;v<n;++v)for(int q=0;q<(1<<n);++q)if(!(q&(1<<v)))
   cost[q]=std::min(cost[q],cost[q|(1<<v)]);
  return cache.emplace(removed,std::move(cost)).first->second;
 }
};
Profile profile(Graph&g,const Contacts&ct){
 std::vector<std::pair<int,int>> edges=g.edges,contacts;
 for(int tip=0;tip<4;++tip)for(int v=0;v<g.n;++v)if(ct[tip]&(1<<v))contacts.push_back({v,tip});
 for(auto[v,t]:contacts)edges.push_back({v,g.n+t});
 std::vector<std::vector<std::pair<int,int>>> neighbors(g.n+4);
 for(unsigned i=0;i<edges.size();++i){auto[a,b]=edges[i];neighbors[a].push_back({b,i});neighbors[b].push_back({a,i});}
 Profile result;result.fill(99);int ni=g.edges.size();
 auto walk=[&](auto&&self,int available,int selected,int internal,int tips,int size)->void{
  if(!available){const auto&covers=g.covers(internal);
   for(int covered=0;covered<16;++covered){int forced=0;
    for(unsigned k=0;k<contacts.size();++k){auto[v,t]=contacts[k];
     if(!(covered&(1<<t))&&!(selected&(1<<(ni+k))))forced|=1<<v;}
    int value=covers[forced]-size;
    result[16*tips+covered]=std::min(result[16*tips+covered],value);
   }return;
  }
  int v=__builtin_ctz((unsigned)available),rest=available^(1<<v);
  self(self,rest,selected,internal,tips,size);
  for(auto[w,i]:neighbors[v])if(rest&(1<<w)){
   int ts=tips;if(v>=g.n)ts|=1<<(v-g.n);if(w>=g.n)ts|=1<<(w-g.n);
   self(self,rest^(1<<w),selected|(1<<i),internal|(i<ni?1<<i:0),ts,size+1);
  }
 };walk(walk,(1<<(g.n+4))-1,0,0,0,0);
 for(int bit=16;bit<256;bit<<=1)for(int state=0;state<256;++state)if(state&bit)result[state]=std::min(result[state],result[state^bit]);
 Profile out;for(int state=0;state<256;++state)out[state]=result[state^240];return out;
}
Profile augmented_profile(Graph base,const Contacts&ct){
 std::vector<std::pair<int,int>>edges=base.edges;int ni=edges.size();
 for(int t=0;t<4;++t)for(int v=0;v<base.n;++v)if(ct[t]&(1<<v))edges.push_back({v,base.n+t});
 assert(edges.size()<32);std::map<std::pair<int,int>,int>index;
 for(unsigned i=0;i<edges.size();++i)index[edges[i]]=i;
 std::vector<unsigned>triangles;
 for(int a=0;a<base.n+4;++a)for(int b=a+1;b<base.n+4;++b)for(int c=b+1;c<base.n+4;++c)
  if(index.count({a,b})&&index.count({a,c})&&index.count({b,c}))
   triangles.push_back((1u<<index[{a,b}])|(1u<<index[{a,c}])|(1u<<index[{b,c}]));
 std::set<unsigned>states{0};for(unsigned triangle:triangles){auto old=states;
  for(unsigned used:old)if(!(used&triangle))states.insert(used|triangle);}
 Profile result;result.fill(99);
 for(unsigned used:states){Graph rem;rem.n=base.n;Contacts contacts=ct;
  for(unsigned i=0;i<edges.size();++i){auto[a,b]=edges[i];
   if(int(i)<ni){if(!(used&(1u<<i)))rem.edges.push_back({a,b});}
   else if(used&(1u<<i))contacts[b-base.n]&=~(1<<a);
  }
  auto p=profile(rem,contacts);int packed=__builtin_popcount(used)/3;
  for(int state=0;state<256;++state)result[state]=std::min(result[state],packed+p[state]);
 }return result;
}
int main(){
 int ns,np;std::cin>>ns>>np;assert(ns>0&&np>0);
 std::vector<std::array<int,3>>core(np);for(auto&r:core)for(int&v:r)std::cin>>v;
 std::sort(core.begin(),core.end(),[](auto&a,auto&b){if(a[2]!=b[2])return a[2]<b[2];return a<b;});
 std::map<Profile,int>class_index;std::vector<Profile>classes;std::vector<int>row_class;
 for(int row=0;row<ns;++row){Graph g;std::cin>>g.n;assert(g.n>=0&&g.n<=6);std::vector<int>adj(g.n);
  for(int&v:adj)std::cin>>v;for(int a=0;a<g.n;++a)for(int b=a+1;b<g.n;++b)if(adj[a]&(1<<b))g.edges.push_back({a,b});
  Contacts ct;for(int&v:ct)std::cin>>v;auto p=augmented_profile(g,ct);
  auto[it,inserted]=class_index.emplace(p,classes.size());if(inserted)classes.push_back(p);row_class.push_back(it->second);
  std::cout<<"V "<<row;for(int v:p)std::cout<<' '<<v;std::cout<<'\n';
 }
 int nc=classes.size();std::vector<char>bad(std::size_t(nc)*nc);
 for(int a=0;a<nc;++a)for(int b=a;b<nc;++b){bool pass=false;
  for(auto[i,j,c]:core)if(c+classes[a][i]+classes[b][j]<=0){pass=true;break;}
  bad[std::size_t(a)*nc+b]=bad[std::size_t(b)*nc+a]=!pass;
 }
 int failures=0;
 for(int a=0;a<ns;++a)for(int b=a;b<ns;++b)if(bad[std::size_t(row_class[a])*nc+row_class[b]]){
  std::cout<<"F "<<a<<' '<<b<<'\n';++failures;
 }
 std::cout<<"S "<<ns<<' '<<nc<<' '<<failures<<'\n';
}
