// Independent full star screen. Matching-first profiles with exact private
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
using Profile=std::array<int,64>;
using Contacts=std::array<int,3>;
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
 for(int tip=0;tip<3;++tip)for(int v=0;v<g.n;++v)if(ct[tip]&(1<<v))contacts.push_back({v,tip});
 for(auto[v,t]:contacts)edges.push_back({v,g.n+t});
 std::vector<std::vector<std::pair<int,int>>> neighbors(g.n+3);
 for(unsigned i=0;i<edges.size();++i){auto[a,b]=edges[i];neighbors[a].push_back({b,i});neighbors[b].push_back({a,i});}
 Profile result;result.fill(99);int ni=g.edges.size();
 auto walk=[&](auto&&self,int available,int selected,int internal,int tips,int size)->void{
  if(!available){const auto&covers=g.covers(internal);
   for(int covered=0;covered<8;++covered){int forced=0;
    for(unsigned k=0;k<contacts.size();++k){auto[v,t]=contacts[k];
     if(!(covered&(1<<t))&&!(selected&(1<<(ni+k))))forced|=1<<v;}
    int value=covers[forced]-size;
    for(int spent=0;spent<8;++spent)if(!(spent&tips))result[8*spent+covered]=std::min(result[8*spent+covered],value);
   }return;
  }
  int v=__builtin_ctz((unsigned)available),rest=available^(1<<v);
  self(self,rest,selected,internal,tips,size);
  for(auto[w,i]:neighbors[v])if(rest&(1<<w)){
   int ts=tips;if(v>=g.n)ts|=1<<(v-g.n);if(w>=g.n)ts|=1<<(w-g.n);
   self(self,rest^(1<<w),selected|(1<<i),internal|(i<ni?1<<i:0),ts,size+1);
  }
 };walk(walk,(1<<(g.n+3))-1,0,0,0,0);return result;
}
bool admissible(const Graph&g,const Contacts&ct){
 std::array<int,12> adj{};
 auto edge=[&](int a,int b){adj[a]|=1<<b;adj[b]|=1<<a;};
 for(int a=0;a<3;++a){for(int b=a+1;b<3;++b)edge(a,b);for(int t=3;t<6;++t)edge(a,t);}
 for(auto[a,b]:g.edges)edge(6+a,6+b);
 for(int v=0;v<g.n;++v){edge(0,6+v);for(int t=0;t<3;++t)if(ct[t]&(1<<v))edge(6+v,3+t);}
 int reached=ct[0]|ct[1]|ct[2],previous=-1;
 while(previous!=reached){previous=reached;for(auto[a,b]:g.edges)
  if(reached&((1<<a)|(1<<b)))reached|=(1<<a)|(1<<b);}
 if(reached!=(1<<g.n)-1)return false;
 for(int a=0;a<g.n+6;++a)for(int b=a+1;b<g.n+6;++b)if(adj[a]&(1<<b)){
  int common=adj[a]&adj[b],size=pc(common);
  if(size>4||(a==0&&size<2))return false;
  if(size==4){int twice=0;for(int v=0;v<g.n+6;++v)if(common&(1<<v))twice+=pc(adj[v]&common);
   if(twice>=8)return false;}
 }return true;
}
std::vector<std::pair<Graph,int>> variants(const Graph&g){
 std::set<int> states{0};std::map<std::pair<int,int>,int> index;
 for(unsigned i=0;i<g.edges.size();++i)index[g.edges[i]]=i;
 for(int a=0;a<g.n;++a)for(int b=a+1;b<g.n;++b)for(int c=b+1;c<g.n;++c){
  if(!index.count({a,b})||!index.count({a,c})||!index.count({b,c}))continue;
  int triangle=(1<<index[{a,b}])|(1<<index[{a,c}])|(1<<index[{b,c}]);
  auto prior=states;for(int used:prior)if(!(used&triangle))states.insert(used|triangle);
 }
 std::vector<std::pair<Graph,int>> result;
 for(int used:states)if(used){Graph h;h.n=g.n;for(unsigned i=0;i<g.edges.size();++i)if(!(used&(1<<i)))h.edges.push_back(g.edges[i]);
  result.push_back({std::move(h),pc(used)/3});}
 return result;
}
struct Row{Profile p;int n;std::vector<std::pair<int,int>> edges;Contacts ct;};
int main(){
 int ns,np,nt,ng;std::cin>>ns>>np>>nt>>ng;
 std::vector<std::array<int,2>> single(ns);for(auto&r:single)for(int&v:r)std::cin>>v;
 std::vector<std::array<int,3>> pair(np);for(auto&r:pair)for(int&v:r)std::cin>>v;
 std::vector<std::array<int,4>> triple(nt);for(auto&r:triple)for(int&v:r)std::cin>>v;
 auto singleton=[&](const Profile&p){for(auto[a,c]:single)if(p[a]+c<=0)return true;return false;};
 auto dominates=[](const Profile&a,const Profile&b){for(int i=0;i<64;++i)if(a[i]<b[i])return false;return true;};
 std::vector<Row>frontier;long accepted=0,ordinary=0,augmented=0;
 for(int gi=0;gi<ng;++gi){Graph g;std::cin>>g.n;std::vector<int>adj(g.n);
  for(int&v:adj)std::cin>>v;for(int a=0;a<g.n;++a)for(int b=a+1;b<g.n;++b)if(adj[a]&(1<<b))g.edges.push_back({a,b});
  auto remainder=variants(g);std::vector<int>opts;for(int m=1;m<(1<<g.n);++m)if(pc(m)<=2)opts.push_back(m);
  for(int a:opts)for(int b:opts)for(int c:opts){Contacts ct{a,b,c};if(!admissible(g,ct))continue;++accepted;
   Profile p=profile(g,ct);if(singleton(p)){++ordinary;continue;}
   for(auto&[h,k]:remainder){auto q=profile(h,ct);for(int i=0;i<64;++i)p[i]=std::min(p[i],k+q[i]);}
   if(singleton(p)){++augmented;continue;}
   if(std::any_of(frontier.begin(),frontier.end(),[&](const Row&r){return dominates(r.p,p);}))continue;
   std::erase_if(frontier,[&](const Row&r){return dominates(p,r.p);});frontier.push_back({p,g.n,g.edges,ct});
  }
 }
 int n=frontier.size();std::vector<std::set<int>>bad(n);int bp=0,bt=0,miss=0;
 for(int a=0;a<n;++a)for(int b=0;b<=a;++b){bool good=false;
  for(auto[i,j,c]:pair)if(c+frontier[a].p[i]+frontier[b].p[j]<=0){good=true;break;}
  if(!good){bad[a].insert(b);bad[b].insert(a);++bp;}}
 for(int a=0;a<n;++a)for(int b:bad[a])if(b<=a)for(int c:bad[b])if(c<=b&&bad[a].count(c)){
  ++bt;bool good=false;for(auto[i,j,k,cost]:triple)
   if(cost+frontier[a].p[i]+frontier[b].p[j]+frontier[c].p[k]<=0){good=true;break;}
  miss+=!good;
 }
 std::cout<<"{\"side_patterns\":"<<accepted<<",\"ordinary_singletons\":"<<ordinary
 <<",\"additional_singletons\":"<<augmented<<",\"remaining_sides\":"<<accepted-ordinary-augmented
 <<",\"maximal_profiles\":"<<n<<",\"pair_states\":"<<np<<",\"triple_states\":"<<nt
 <<",\"residual_pairs\":"<<bp<<",\"pairwise_uncovered_triples\":"<<bt<<",\"uncovered_triples\":"<<miss
 <<",\"frontier_rows\":[";
 for(int i=0;i<n;++i){if(i)std::cout<<',';const auto&r=frontier[i];std::cout<<"{\"n\":"<<r.n<<",\"edges\":[";
  bool first=true;for(auto[a,b]:r.edges){if(!first)std::cout<<',';first=false;std::cout<<'['<<a<<','<<b<<']';}
  std::cout<<"],\"contacts\":["<<r.ct[0]<<','<<r.ct[1]<<','<<r.ct[2]<<"],\"profile\":[";
  for(int k=0;k<64;++k){if(k)std::cout<<',';std::cout<<r.p[k];}std::cout<<"]}";
 }std::cout<<"]}\n";return miss?1:0;
}
