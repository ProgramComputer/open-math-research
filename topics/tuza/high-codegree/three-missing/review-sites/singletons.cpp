// Independent ordinary-site singleton reconstruction. Matching-first exact
// enumeration, no producer code or certificate inputs.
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
int main(){std::string record;while(std::cin>>record){G g(record);auto w=singleton(g);if(w.cost<=0)std::cout<<record<<" S "<<w.r<<" "<<w.m<<" "<<w.q<<"\n";else std::cout<<record<<" P\n";}}
