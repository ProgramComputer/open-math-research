// Independent matching-first partial-spoke empty-root profiles and zero states.
#define main unused_census_main
#include "census.cpp"
#undef main
#include <set>
struct Witness{U r=0,m=0,q=0;};
struct Value{int cost=99;Witness witness;};
int main(int argc,char**argv){
 if(argc!=3)return 2;std::ifstream input(argv[1]);std::ofstream out(argv[2]);std::string s;int root,shape;long cases=0,roots=0,witnesses=0,zero_count=0;
 while(input>>s>>root>>shape){
  assert(shape==0);Graph g(s);std::vector<int>common,priv;
  for(int v=0;v<g.n;v++)if(v!=root)(g.a[root]>>v&1?common:priv).push_back(v);
  assert(common.size()==4&&priv.size()<=6);
  for(int a:common)for(int b:common)assert(!(g.a[a]>>b&1));
  int n=priv.size(),d=n+4;std::vector<int>names=priv;names.insert(names.end(),common.begin(),common.end());
  std::vector<Edge>ee;std::array<std::array<int,10>,10>idx{};for(auto&r:idx)r.fill(-1);
  for(int a=0;a<d;a++)for(int b=a+1;b<d;b++)if(g.a[names[a]]>>names[b]&1){idx[a][b]=idx[b][a]=ee.size();ee.push_back({a,b});}
  std::map<U,int>packed{{0,0}};
  for(int a=0;a<d;a++)for(int b=a+1;b<d;b++)for(int c=b+1;c<d;c++)if(idx[a][b]>=0&&idx[a][c]>=0&&idx[b][c]>=0){
   U t=(1U<<idx[a][b])|(1U<<idx[a][c])|(1U<<idx[b][c]);auto old=packed;for(auto[used,count]:old)if(!(used&t))packed[used|t]=count+1;
  }
  std::array<Value,64>cost;std::map<std::pair<int,int>,Witness>zeros;U full=(1U<<d)-1,private_mask=(1U<<n)-1;
  for(const auto&entry:packed){U removed=entry.first;int count=entry.second;
   std::array<U,10>adj{};for(int e=0;e<(int)ee.size();e++)if(!(removed>>e&1)){auto[a,b]=ee[e];adj[a]|=1U<<b;adj[b]|=1U<<a;}
   std::array<U,1024>exposed{};
   for(U q=0;q<=full;q++)for(int e=0;e<(int)ee.size();e++)if(!(removed>>e&1)){auto[a,b]=ee[e];if(!(q&((1U<<a)|(1U<<b))))exposed[q]|=1U<<e;}
   auto visit=[&](auto&&self,U available,U vertices,U matching)->void{
    if(available){int a=first(available);U rest=available^(1U<<a);
     for(U nb=adj[a]&rest;nb;nb&=nb-1){int b=first(nb);self(self,rest^(1U<<b),vertices|(1U<<a)|(1U<<b),matching|(1U<<idx[a][b]));}
     self(self,rest,vertices,matching);return;
    }
    cases++;U relevant=0;
    for(int e=0;e<(int)ee.size();e++)if(!((removed|matching)>>e&1)){auto[a,b]=ee[e];if(vertices&((1U<<a)|(1U<<b)))relevant|=1U<<e;}
    for(U q=0;q<=full;q++){
     if(exposed[q]&relevant)continue;
     int active=(vertices&~q)>>n,covered=q>>n;
     if(active&&count+pc(q)==pc(matching))zeros[{active,covered}]={removed,matching,q};
     for(int c=0;c<4;c++)if(!(vertices>>(n+c)&1)){
      if(!(q>>(n+c)&1)&&(adj[n+c]&~q))continue;
      int value=count+pc(q&private_mask)-pc(matching),state=16*c+covered;
      if(value<cost[state].cost)cost[state]={value,{removed,matching,q}};
     }
    }
   };visit(visit,full,0,0);
  }
  auto validate=[&](Witness w,int forbidden,int value,bool zero){
   assert(packed.count(w.r)&&!(w.r&w.m));U vertices=0;
   for(int e=0;e<(int)ee.size();e++)if(w.m>>e&1){auto[a,b]=ee[e];U ends=(1U<<a)|(1U<<b);assert(!(ends&vertices));vertices|=ends;}
   U active=vertices&~w.q;
   if(forbidden>=0){assert(!(vertices>>(n+forbidden)&1));active|=(1U<<(n+forbidden))&~w.q;}
   for(int e=0;e<(int)ee.size();e++)if(!((w.r|w.m)>>e&1)){auto[a,b]=ee[e];U ends=(1U<<a)|(1U<<b);if(active&ends)assert(w.q&ends);}
   assert(packed.at(w.r)+pc(w.q&(zero?full:private_mask))-pc(w.m)==value);
  };
  out<<s<<' '<<root;
  for(int state=0;state<64;state++){assert(cost[state].cost<99&&int(cost[state].witness.q>>n)==state%16);validate(cost[state].witness,state/16,cost[state].cost,false);out<<' '<<cost[state].cost;witnesses++;}
  out<<' '<<zeros.size();for(auto[key,w]:zeros){validate(w,-1,0,true);out<<' '<<key.first<<' '<<key.second;zero_count++;}out<<'\n';roots++;
 }
 std::cout<<"{\"roots\":"<<roots<<",\"matching_cases\":"<<cases<<",\"positive_partial_state_witnesses\":"<<witnesses<<",\"active_zero_states\":"<<zero_count<<"}\n";
}
