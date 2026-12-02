// Independent general-site review: matching-first singleton certificates and
// cover-first full-star profiles. No producer source or header is imported.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
using U=std::uint64_t;
using Edge=std::pair<int,int>;
int pc(U n){return __builtin_popcountll(n);}
struct G {
 int n; std::vector<Edge> e; std::vector<unsigned> adj;
 G(const std::string&s):n(s[0]-63),adj(n) {
  if(n<5||n>11||s.size()!=1+(n*(n-1)/2+5)/6)throw std::runtime_error("graph6");
  int k=0;
  for(int b=1;b<n;b++)for(int a=0;a<b;a++,k++)if((s[1+k/6]-63)&(1<<(5-k%6))) {
   e.emplace_back(a,b);adj[a]|=1u<<b;adj[b]|=1u<<a;
  }
 }
};
std::vector<U> packs(int n,const std::vector<Edge>&e) {
 std::vector<U> result{0};
 int lookup[11][11];for(auto&r:lookup)std::fill(r,r+11,-1);
 for(int i=0;i<int(e.size());i++){auto[a,b]=e[i];lookup[a][b]=lookup[b][a]=i;}
 for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)
  if(lookup[a][b]>=0&&lookup[a][c]>=0&&lookup[b][c]>=0) {
   U t=(U(1)<<lookup[a][b])|(U(1)<<lookup[a][c])|(U(1)<<lookup[b][c]);
   auto size=result.size();for(unsigned j=0;j<size;j++)if(!(result[j]&t))result.push_back(result[j]|t);
  }
 std::sort(result.begin(),result.end());result.erase(std::unique(result.begin(),result.end()),result.end());return result;
}
struct W {int cost=99;U r=0,m=0;unsigned q=0;};
W singleton(const G&g) {
 auto pp=packs(g.n,g.e);U all=(U(1)<<g.e.size())-1;
 std::vector<U> stars(g.n);
 for(int i=0;i<int(g.e.size());i++){auto[a,b]=g.e[i];stars[a]|=U(1)<<i;stars[b]|=U(1)<<i;}
 for(U r:pp) {
  std::map<U,std::pair<int,unsigned>> memo;memo[0]={0,0};
  auto cover=[&](auto&& self,U e)->std::pair<int,unsigned>{
   if(auto it=memo.find(e);it!=memo.end())return it->second;
   auto[a,b]=g.e[__builtin_ctzll(e)];
   auto x=self(self,e&~stars[a]),y=self(self,e&~stars[b]);
   if(x.first<=y.first)return memo[e]={x.first+1,x.second|(1u<<a)};
   return memo[e]={y.first+1,y.second|(1u<<b)};
  };
  W answer;
  auto enumerate=[&](auto&&self,unsigned available,U m)->void {
   if(answer.cost<=0)return;
   if(!available) {
    auto[cost,q]=cover(cover,all&~(r|m));
    int net=pc(r)/3+cost-pc(m);
    if(net<=0)answer={net,r,m,q};return;
   }
   int a=__builtin_ctz(available);unsigned rest=available^(1u<<a);
   for(int i=0;i<int(g.e.size());i++)if(!((r|m)>>i&1)) {
    auto[x,y]=g.e[i];int b=x==a?y:y==a?x:-1;
    if(b>=0&&(rest>>b&1))self(self,rest^(1u<<b),m|(U(1)<<i));
   }self(self,rest,m);
  };
  enumerate(enumerate,(1u<<g.n)-1,0);
  if(answer.cost<=0)return answer;
 }return {};
}
struct Geometry {
 std::vector<Edge> e;unsigned ends[15]{},touch[64]{};
 Geometry(){for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)e.emplace_back(a,b);
  for(int j=0;j<15;j++){auto[a,b]=e[j];ends[j]=(1u<<a)|(1u<<b);}
  for(unsigned q=0;q<64;q++)for(int j=0;j<15;j++)if(q&ends[j])touch[q]|=1u<<j;
 }
};
struct SmallOracle {
 const Geometry&g;unsigned edges;int memo[64];
 SmallOracle(const Geometry&gg,unsigned ee):g(gg),edges(ee){std::fill(memo,memo+64,-1);memo[0]=0;}
 int get(unsigned available){int&v=memo[available];if(v>=0)return v;
  unsigned low=available&-available,rest=available^low;v=get(rest);
  for(int j=0;j<15;j++)if((edges>>j&1)&&(g.ends[j]&low)) {
   unsigned other=g.ends[j]^low;if(other&rest)v=std::max(v,1+get(rest^other));
  }return v;
 }
 unsigned matching(unsigned available){if(!available)return 0;
  unsigned low=available&-available,rest=available^low;
  if(get(available)==get(rest))return matching(rest);
  for(int j=0;j<15;j++)if((edges>>j&1)&&(g.ends[j]&low)){
   unsigned other=g.ends[j]^low;
   if((other&rest)&&get(available)==1+get(rest^other))return(1u<<j)|matching(rest^other);
  }throw std::runtime_error("small matching reconstruction");
 }
};
struct Price {int cost=99;unsigned r=0,m=0,q=0;int partial=0;};
std::vector<Price> full_profiles(const Geometry&g,unsigned site,int k) {
 unsigned limit=1u<<k,pages=limit-1,actual=pages;
 for(int j=0;j<15;j++)if(site>>j&1)actual|=g.ends[j];
 std::vector<Edge> present;std::vector<int> index;
 for(int j=0;j<15;j++)if(site>>j&1){present.push_back(g.e[j]);index.push_back(j);}
 auto pp=packs(6,present);std::vector<Price> table(limit*limit);
 for(U compressed:pp){unsigned r=0;for(int j=0;j<int(present.size());j++)if(compressed>>j&1)r|=1u<<index[j];
  unsigned remainder=site^r;SmallOracle oracle(g,remainder);
  for(unsigned q=0;q<64;q++){
   if(q&~actual)continue;
   unsigned forced=remainder&~g.touch[q],occupied=0;bool valid=true;
   for(int j=0;j<15;j++)if(forced>>j&1){if(occupied&g.ends[j]){valid=false;break;}occupied|=g.ends[j];}
   if(!valid)continue;
   for(unsigned free=0;free<limit;free++){
    unsigned blocked=pages^free;if(blocked&occupied)continue;
    unsigned available=actual&~(blocked|occupied);
    int cost=pc(r)/3+pc(q)-pc(forced)-oracle.get(available);
    auto&w=table[free*limit+(q&pages)];
    if(cost<w.cost)w={cost,r,forced|oracle.matching(available),q,0};
   }
  }
 }
 // Exact required page cover is relaxed to a subset of the selected cover.
 for(unsigned bit=1;bit<limit;bit<<=1)for(unsigned free=0;free<limit;free++)for(unsigned q=0;q<limit;q++)if(!(q&bit)){
  auto&w=table[free*limit+q];const auto&other=table[free*limit+(q|bit)];if(other.cost<w.cost)w=other;
 }
 return table;
}
int main(){Geometry geometry;int id,k,drop;unsigned site;std::string code;
 while(std::cin>>id>>code>>site>>k>>drop){G link(code);
  if(drop){auto w=singleton(link);if(w.cost>0)throw std::runtime_error("failed positive singleton reconstruction");
   std::cout<<id<<" S "<<w.r<<' '<<w.m<<' '<<w.q<<'\n';continue;
  }
  auto table=full_profiles(geometry,site,k);unsigned limit=1u<<k,pages=limit-1;SmallOracle oracle(geometry,site);
  std::cout<<id<<" P";
  for(unsigned free=0;free<limit;free++)for(unsigned q=0;q<limit;q++){
   auto old=table[free*limit+q],chosen=old;
   unsigned selected=(pages^free)|q,available=q&free;
   int value=pc(selected)-oracle.get(available);
   if(value<chosen.cost)chosen={value,0,oracle.matching(available),selected,1};
   std::cout<<' '<<old.cost<<' '<<chosen.cost<<' '<<chosen.partial<<' '<<chosen.r<<' '<<chosen.m<<' '<<chosen.q;
  }std::cout<<'\n';
 }
}
