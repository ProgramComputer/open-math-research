// Independent matching-first boundary costs, with every state witnessed.
#define main unused_independent_census_main
#include "census.cpp"
#undef main
#include <functional>
#include <set>
struct Witness{U triangles=0,matching=0,q=0;};
struct Cost{int value=99;Witness witness;};
int main(int argc,char**argv){
 if(argc!=3)return 2;std::ifstream input(argv[1]);std::ofstream out(argv[2]);std::string record;int root,shape;long cases=0,roots=0,states_checked=0;
 while(input>>record>>root>>shape){
  Graph g(record);std::vector<int>common,priv;
  for(int v=0;v<g.n;v++)if(v!=root)(g.a[root]>>v&1?common:priv).push_back(v);
  assert(common.size()==4&&priv.size()<=6);std::vector<Edge>rim;
  for(int a:common)for(int b:common)if(a<b&&(g.a[a]>>b&1))rim.push_back({a,b});
  assert(rim.size()==(unsigned)shape&&(shape==1||shape==2));auto old=common;common={rim[0].first,rim[0].second};
  if(shape==2){common.push_back(rim[1].first);common.push_back(rim[1].second);}
  else for(int v:old)if(v!=common[0]&&v!=common[1])common.push_back(v);
  assert(std::set<int>(common.begin(),common.end()).size()==4);
  for(auto[a,b]:rim)for(int v:priv)assert(!((g.a[a]>>v&1)&&(g.a[b]>>v&1)));
  std::vector<int>vertices=priv;vertices.insert(vertices.end(),common.begin(),common.end());int n=priv.size(),d=vertices.size();U qfull=(1U<<n)-1;
  std::vector<Edge>ee;std::array<std::array<int,10>,10>idx{};for(auto&r:idx)r.fill(-1);
  for(int a=0;a<n;a++)for(int b=a+1;b<d;b++)if(g.a[vertices[a]]>>vertices[b]&1){idx[a][b]=idx[b][a]=ee.size();ee.push_back({a,b});}
  std::map<U,std::vector<std::array<int,3>>>packings{{0,{}}};
  for(int a=0;a<d;a++)for(int b=a+1;b<d;b++)for(int c=b+1;c<d;c++)if(idx[a][b]>=0&&idx[a][c]>=0&&idx[b][c]>=0){
   U t=(1U<<idx[a][b])|(1U<<idx[a][c])|(1U<<idx[b][c]);auto copy=packings;
   for(auto[used,pp]:copy)if(!(used&t)){pp.push_back({a,b,c});packings[used|t]=pp;}
  }
  std::array<Cost,256>cost;
  for(const auto&entry:packings){U removed=entry.first;int nr=entry.second.size();std::array<U,10>adj{};
   for(int e=0;e<(int)ee.size();e++)if(!(removed>>e&1)){auto[a,b]=ee[e];adj[a]|=1U<<b;adj[b]|=1U<<a;}
   auto enumerate=[&](auto&&self,U available,U occupied,U matching)->void{
    if(available){int a=first(available);U rest=available^(1U<<a);
     for(U nb=adj[a]&rest;nb;nb&=nb-1){int b=first(nb);self(self,rest^(1U<<b),occupied|(1U<<a)|(1U<<b),matching|(1U<<idx[a][b]));}
     self(self,rest,occupied,matching);return;
    }
    cases++;
    for(U q=0;q<=qfull;q++){
     int required=0;bool ok=true;
     for(int e=0;e<(int)ee.size();e++)if(!((removed|matching)>>e&1)){
      auto[a,b]=ee[e];if(q>>a&1)continue;
      if(b<n){if(!(q>>b&1)){ok=false;break;}}
      else required|=1<<(b-n);
     }
     if(!ok)continue;int state=16*(occupied>>n)+required,value=nr+pc(q)-pc(matching);
     if(value<cost[state].value)cost[state]={value,{removed,matching,q}};
    }
   };enumerate(enumerate,(1U<<d)-1,0,0);
  }
  for(int bit=1;bit<256;bit<<=1)for(int state=0;state<256;state++)if(state&bit)
   if(cost[state^bit].value<cost[state].value)cost[state]=cost[state^bit];
  out<<record<<' '<<root;
  for(int state=0;state<256;state++){
   Cost chosen=cost[state^240];auto w=chosen.witness;int spent=state/16,covered=state%16;assert(chosen.value<99&&!(w.q&~qfull));
   U used_vertices=0;assert(!(w.triangles&w.matching));assert(packings.count(w.triangles));
   U union_edges=0;for(auto t:packings.at(w.triangles)){
    U mask=(1U<<idx[t[0]][t[1]])|(1U<<idx[t[0]][t[2]])|(1U<<idx[t[1]][t[2]]);assert(pc(mask)==3&&!(mask&union_edges));union_edges|=mask;
   }assert(union_edges==w.triangles);
   for(int e=0;e<(int)ee.size();e++)if(w.matching>>e&1){auto[a,b]=ee[e];U endpoints=(1U<<a)|(1U<<b);assert(!(endpoints&used_vertices));used_vertices|=endpoints;}
   assert(!((used_vertices>>n)&spent));
   for(int e=0;e<(int)ee.size();e++)if(!((w.triangles|w.matching)>>e&1)){
    auto[a,b]=ee[e];assert((w.q>>a&1)||(b<n?(w.q>>b&1):(covered>>(b-n)&1)));
   }
   assert(chosen.value==(int)packings.at(w.triangles).size()+pc(w.q)-pc(w.matching));out<<' '<<chosen.value;states_checked++;
  }
  out<<'\n';roots++;
 }
 std::cout<<"{\"roots\":"<<roots<<",\"matching_cases\":"<<cases<<",\"positive_boundary_witnesses_checked\":"<<states_checked<<"}\n";
}
