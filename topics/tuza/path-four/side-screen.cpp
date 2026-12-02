// Producer implementation for the proposed P4 local reduction.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using Mask=unsigned;
using Contacts=std::array<Mask,4>;
using Profile=std::array<int,256>;
struct Graph {
 int n;std::array<Mask,6> adj{};std::array<int,64> nu{},forced{};
 Mask full()const{return (1u<<n)-1;}
 void prepare(){
  for(Mask m=1;m<=full();++m){int v=std::countr_zero(m);Mask r=m&(m-1);nu[m]=nu[r];
   for(Mask w=adj[v]&r;w;w&=w-1)nu[m]=std::max(nu[m],1+nu[r^(w&-w)]);}
  for(Mask q=0;q<=full();++q){Mask r=full()^q;forced[q]=0;
   for(int v=0;v<n;++v)if(r>>v&1){Mask nb=adj[v]&r;
    if(std::popcount(nb)>1){forced[q]=-1;break;}if(nb)forced[q]|=(1<<v);}}
 }
 bool admissible(const Contacts&ct)const {
  Mask reached=0;for(auto m:ct)reached|=m;
  for(int v=0;v<n;++v){int d=std::popcount(adj[v]);for(auto m:ct)d+=(m>>v)&1;if(d>4)return false;}
  for(int k=0;k<n;++k)for(int v=0;v<n;++v)if(reached>>v&1)reached|=adj[v];
  if(reached!=full())return false;
  std::array<Mask,12> local{};
  auto edge=[&](int a,int b){local[a]|=1<<b;local[b]|=1<<a;};
  edge(0,1);for(int v=2;v<6;++v){edge(0,v);edge(1,v);}for(int v=2;v<5;++v)edge(v,v+1);
  for(int v=0;v<n;++v){edge(0,6+v);for(int w=v+1;w<n;++w)if(adj[v]>>w&1)edge(6+v,6+w);
   for(int t=0;t<4;++t)if(ct[t]>>v&1)edge(2+t,6+v);}
  for(int v=0;v<n+6;++v)for(int w=v+1;w<n+6;++w)if(local[v]>>w&1){
   Mask common=local[v]&local[w];int d=std::popcount(common);
   if(d>4||(v==0&&d<2))return false;
   if(d==4){int twice=0;for(int k=0;k<n+6;++k)if(common>>k&1)twice+=std::popcount(local[k]&common);
    if(twice>=8)return false;}
  }
  return true;
 }
 Profile profile(const Contacts&ct)const {
  Profile cost;cost.fill(99);
  std::array<Mask,4> chosen{};
  for(Mask q=0;q<=full();++q){if(forced[q]<0)continue;Mask f=forced[q];
   auto visit=[&](auto&&self,int t,Mask ends,Mask tips)->void{
    if(t==4){Mask needed=0;for(int j=0;j<4;++j)if(ct[j]&~q&~chosen[j])needed|=1<<j;
     int size=std::popcount(f)/2+std::popcount(tips)+nu[full()&~(f|ends)];
     int s=16*tips+needed;cost[s]=std::min(cost[s],std::popcount(q)-size);return;}
    chosen[t]=0;self(self,t+1,ends,tips);
    for(Mask options=ct[t]&~(ends|f);options;options&=options-1){Mask b=options&-options;
     chosen[t]=b;self(self,t+1,ends|b,tips|(1<<t));}
   };visit(visit,0,0,0);
  }
  for(int bit=1;bit<256;bit<<=1)for(int s=0;s<256;++s)if(s&bit)cost[s]=std::min(cost[s],cost[s^bit]);
  Profile result;for(int s=0;s<256;++s)result[s]=cost[s^240];return result;
 }
};
std::vector<std::pair<Graph,int>> remainders(Graph g){
 std::vector<std::pair<Graph,int>> result{{g,0}};std::set<std::array<Mask,6>> seen{g.adj};
 for(int a=0;a<g.n;++a)for(int b=a+1;b<g.n;++b)for(int c=b+1;c<g.n;++c){
  int size=result.size();for(int i=0;i<size;++i){auto [h,k]=result[i];
   if(!(h.adj[a]>>b&1)||!(h.adj[a]>>c&1)||!(h.adj[b]>>c&1))continue;
   h.adj[a]^=(1<<b)|(1<<c);h.adj[b]^=(1<<a)|(1<<c);h.adj[c]^=(1<<a)|(1<<b);
   if(seen.insert(h.adj).second){h.prepare();result.push_back({h,k+1});}}
 }return result;
}
std::string escaped(const std::string& s){std::string r;for(char c:s){if(c==92)r.push_back(92);r.push_back(c);}return r;}
struct Row{Profile p;Graph g;Contacts ct;std::string record;};
int main(){
 int ns,np,ng;std::cin>>ns>>np>>ng;
 std::vector<std::pair<int,int>> singles(ns);for(auto&[a,b]:singles)std::cin>>a>>b;
 std::vector<std::array<int,3>> pairs(np);std::set<int> coordinates;for(auto&[a,b,c]:pairs){std::cin>>a>>b>>c;coordinates.insert(a);coordinates.insert(b);}
 auto singleton=[&](const Profile&p){return std::any_of(singles.begin(),singles.end(),[&](auto x){return p[x.first]+x.second<=0;});};
 auto dominates=[&](const Profile&a,const Profile&b){for(int i:coordinates)if(a[i]<b[i])return false;return true;};
 std::vector<Row> frontier;long raw=0,accepted=0,single=0,augmented=0;
 for(int gi=0;gi<ng;++gi){Graph g{};std::string record;std::cin>>g.n>>record;int k=0;
  for(int b=1;b<g.n;++b)for(int a=0;a<b;++a,++k)if((record[1+k/6]-63)>>(5-k%6)&1){g.adj[a]|=1<<b;g.adj[b]|=1<<a;}
  g.prepare();auto variants=remainders(g);std::vector<Mask> one{0},two{0};
  for(Mask m=1;m<=g.full();++m){if(std::popcount(m)<=1)one.push_back(m);if(std::popcount(m)<=2)two.push_back(m);}
  for(Mask a:two)for(Mask b:one)for(Mask c:one)for(Mask d:two){++raw;Contacts ct{a,b,c,d};
   if(!g.admissible(ct))continue;++accepted;auto p=g.profile(ct);
   if(singleton(p)){++single;continue;}
   for(const auto&[h,packed]:variants)if(packed){auto pp=h.profile(ct);for(int i=0;i<256;++i)p[i]=std::min(p[i],packed+pp[i]);}
   if(singleton(p)){++augmented;continue;}
   if(std::any_of(frontier.begin(),frontier.end(),[&](const Row&r){return dominates(r.p,p);}))continue;
   std::erase_if(frontier,[&](const Row&r){return dominates(p,r.p);});frontier.push_back({p,g,ct,record});
  }
  std::cerr<<g.n<<' '<<gi<<' '<<accepted<<' '<<frontier.size()<<'\n';
 }
 int worst=-99,fail=0;std::array<int,5> witness{};
 for(int i=0;i<int(frontier.size());++i)for(int j=0;j<int(frontier.size());++j){int best=99,aa=0,bb=0;
  for(auto[a,b,c]:pairs){int v=c+frontier[i].p[a]+frontier[j].p[b];if(v<best){best=v;aa=a;bb=b;}}
  if(best>worst){worst=best;witness={i,j,best,aa,bb};}if(best>0)++fail;
 }
 std::cout<<"{\"core_templates\":"<<np<<",\"coordinates\":"<<coordinates.size()<<",\"raw_choices\":"<<raw<<",\"accepted\":"<<accepted<<",\"singletons\":"<<single
 <<",\"additional_singletons\":"<<augmented<<",\"remaining\":"<<accepted-single-augmented
 <<",\"frontier\":"<<frontier.size()<<",\"worst_deficit\":"<<worst<<",\"failed_ordered_pairs\":"<<fail
 <<",\"worst_pair\":[";for(int i=0;i<5;++i){if(i)std::cout<<',';std::cout<<witness[i];}
 std::cout<<"],\"frontier_rows\":[";
 for(unsigned i=0;i<frontier.size();++i){if(i)std::cout<<',';auto&r=frontier[i];std::cout<<"{\"n\":"<<r.g.n<<",\"graph6\":\""<<escaped(r.record)<<"\",\"contacts\":[";
  for(int t=0;t<4;++t){if(t)std::cout<<',';std::cout<<r.ct[t];}std::cout<<"],\"profile\":[";
  for(int k=0;k<256;++k){if(k)std::cout<<',';std::cout<<r.p[k];}std::cout<<"]}";
 }std::cout<<"]}\n";
}
