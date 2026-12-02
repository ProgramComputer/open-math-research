// Independent cover-first five-clique side review. No submitted code imported.
// Exact integer optimization, with a direct positive-witness check per side.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using Mask=unsigned;
using Edge=std::pair<int,int>;
using Tri=std::array<int,3>;
int bits(Mask x){return __builtin_popcount(x);}
int first(Mask x){return __builtin_ctz(x);}
struct PrivateWitness {Mask triangles=0,matching=0,q=0;};
struct Value {int cost=100;PrivateWitness witness;};
struct Choice {int cost=100;PrivateWitness private_witness;std::array<Mask,4> contacts{};};
struct Interface {int spent,covered,cost;Mask matching,q;};

struct PrivateData {
 int n;Mask full;std::vector<Edge> edges;
 std::array<std::array<int,6>,6> index{};
 std::map<Mask,std::vector<Tri>> packs;
 std::array<std::array<Value,64>,64> value{};
 PrivateData(int order,const std::array<Mask,6>&adj):n(order),full((1U<<n)-1){
  for(auto &row:index)row.fill(-1);
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if(adj[a]>>b&1U){
   index[a][b]=index[b][a]=edges.size();edges.push_back({a,b});
  }
  packs[0]={};
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)
   if(index[a][b]>=0&&index[a][c]>=0&&index[b][c]>=0){
    Mask t=(1U<<index[a][b])|(1U<<index[a][c])|(1U<<index[b][c]);
    auto old=packs;for(auto &[used,packing]:old)if(!(used&t)){
     auto next=packing;next.push_back({a,b,c});packs[used|t]=next;
    }
   }
  // For each private triangle packing R, enumerate Q first. Edges outside
  // Q and R must be a forced matching, extended optimally away from contacts.
  for(auto &[removed,packing]:packs){
   std::array<Mask,6> residual{};
   for(int e=0;e<(int)edges.size();e++)if(!(removed>>e&1U)){
    auto [a,b]=edges[e];residual[a]|=1U<<b;residual[b]|=1U<<a;
   }
   std::array<int,64> nu{};std::array<Mask,64> matching{};
   for(Mask mask=1;mask<=full;mask++){
    int a=first(mask);Mask rest=mask^(1U<<a);nu[mask]=nu[rest];matching[mask]=matching[rest];
    for(Mask nb=residual[a]&rest;nb;nb&=nb-1){int b=first(nb);Mask other=rest^(1U<<b);
     if(1+nu[other]>nu[mask]){nu[mask]=1+nu[other];matching[mask]=matching[other]|(1U<<index[a][b]);}
    }
   }
   for(Mask q=0;q<=full;q++){
    Mask forced=0,occupied=0;bool ok=true;
    for(int e=0;e<(int)edges.size();e++)if(!(removed>>e&1U)){
     auto [a,b]=edges[e];Mask ends=(1U<<a)|(1U<<b);
     if(!(q&ends)){if(occupied&ends){ok=false;break;}occupied|=ends;forced|=1U<<e;}
    }
    if(!ok)continue;
    for(Mask blocked=0;blocked<=full;blocked++)if(!(blocked&occupied)){
     Mask available=full&~(blocked|occupied);int cost=(int)packing.size()+bits(q)-bits(forced)-nu[available];
     if(cost<value[blocked][q].cost)value[blocked][q]={cost,{removed,forced|matching[available],q}};
    }
   }
  }
  // Requiring Q to include a mask: minimize over every superset of it.
  for(Mask bit=1;bit<=full;bit<<=1)for(Mask q=0;q<=full;q++)if(!(q&bit))
   for(Mask blocked=0;blocked<=full;blocked++)
    if(value[blocked][q|bit].cost<value[blocked][q].cost)value[blocked][q]=value[blocked][q|bit];
 }
 std::array<Choice,256> profile(const std::array<Mask,4>&contacts)const{
  std::array<Choice,256> exact;std::array<Mask,4> selected{};
  auto visit=[&](auto&&self,int c,Mask blocked,int matched)->void{
   if(c<4){selected[c]=0;self(self,c+1,blocked,matched);
    for(Mask m=contacts[c]&~blocked;m;m&=m-1){Mask v=m&-m;selected[c]=v;self(self,c+1,blocked|v,matched|(1<<c));}
    selected[c]=0;return;
   }
   for(int covered=0;covered<16;covered++){
    Mask required=0;for(int j=0;j<4;j++)if(!(covered>>j&1))required|=contacts[j]&~selected[j];
    auto v=value[blocked][required];int cost=v.cost-bits(matched);int state=16*matched+covered;
    if(cost<exact[state].cost)exact[state]={cost,v.witness,selected};
   }
  };visit(visit,0,0,0);
  for(int bit=1;bit<16;bit<<=1)for(int allowed=0;allowed<16;allowed++)if(allowed&bit)
   for(int covered=0;covered<16;covered++)
    if(exact[16*(allowed^bit)+covered].cost<exact[16*allowed+covered].cost)
     exact[16*allowed+covered]=exact[16*(allowed^bit)+covered];
  std::array<Choice,256> answer;
  for(int spent=0;spent<16;spent++)for(int covered=0;covered<16;covered++)
   answer[16*spent+covered]=exact[16*(15^spent)+covered];
  return answer;
 }
};

std::vector<Edge> link_core(){return {{1,2},{1,3},{1,4},{1,5},{2,3},{2,4},{3,4}};}
std::vector<Interface> singleton_interfaces(){
 auto ee=link_core();std::map<std::pair<int,int>,Interface> best;
 for(Mask mm=0;mm<(1U<<ee.size());mm++){
  Mask occupied=0;bool valid=true;
  for(int e=0;e<(int)ee.size();e++)if(mm>>e&1U){auto[a,b]=ee[e];Mask ends=(1U<<a)|(1U<<b);if(occupied&ends){valid=false;break;}occupied|=ends;}
  if(!valid)continue;
  for(Mask q=0;q<32;q++){
   Mask real_q=q<<1;bool covers=true;
   for(int e=0;e<(int)ee.size();e++)if(!(mm>>e&1U)){auto[a,b]=ee[e];if(!(real_q&((1U<<a)|(1U<<b)))){covers=false;break;}}
   if(!covers)continue;
   int s=(occupied>>2)&15,c=(real_q>>2)&15,k=bits(q)-bits(mm);auto key=std::make_pair(s,c);
   if(!best.count(key)||k<best[key].cost)best[key]={s,c,k,mm,real_q};
  }
 }
 std::vector<Interface> result;for(auto &[key,v]:best)result.push_back(v);return result;
}

std::array<Mask,12> local_graph(int n,const std::array<Mask,6>&private_graph,const std::array<Mask,4>&ct){
 std::array<Mask,12> adj{};auto add=[&](int a,int b){adj[a]|=1U<<b;adj[b]|=1U<<a;};
 for(int a=1;a<6+n;a++)add(0,a);
 for(auto[a,b]:link_core())add(a,b);
 for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if(private_graph[a]>>b&1U)add(6+a,6+b);
 for(int c=0;c<4;c++)for(int a=0;a<n;a++)if(ct[c]>>a&1U)add(2+c,6+a);
 return adj;
}

bool necessary_conditions(int n,const std::array<Mask,12>&adj){
 Mask reached=2;while(true){Mask next=reached;for(Mask m=reached;m;m&=m-1)next|=adj[first(m)];next&=~1U;if(next==reached)break;reached=next;}
 if(reached!=adj[0])return false;
 for(int a=0;a<6+n;a++)for(int b=a+1;b<6+n;b++)if(adj[a]>>b&1U){
  Mask common=adj[a]&adj[b];int number=bits(common);if(number>4||(a==0&&number<2))return false;
  if(number==4){int edges=0;for(int x=0;x<6+n;x++)if(common>>x&1U)for(int y=x+1;y<6+n;y++)if((common>>y&1U)&&(adj[x]>>y&1U))edges++;
   if(edges>3)return false;
  }
 }
 return true;
}

void check_choice(const PrivateData&p,const std::array<Mask,4>&ct,const Choice&choice,int spent,int covered){
 auto w=choice.private_witness;Mask matching_vertices=0;int matching_count=0;
 assert(!(w.q&~p.full));assert(w.matching<(1U<<p.edges.size()));
 Mask triangle_edges=0;
 for(auto t:p.packs.at(w.triangles)){
  assert(t[0]!=t[1]&&t[0]!=t[2]&&t[1]!=t[2]);Mask mask=0;
  for(int a=0;a<3;a++)for(int b=a+1;b<3;b++){assert(p.index[t[a]][t[b]]>=0);mask|=1U<<p.index[t[a]][t[b]];}
  assert(bits(mask)==3&&!(mask&triangle_edges));triangle_edges|=mask;
 }
 assert(triangle_edges==w.triangles);
 for(int e=0;e<(int)p.edges.size();e++)if(w.matching>>e&1U){auto[a,b]=p.edges[e];Mask ends=(1U<<a)|(1U<<b);assert(!(matching_vertices&ends));matching_vertices|=ends;matching_count++;}
 assert(!(w.matching&w.triangles));int contact_count=0;
 for(int c=0;c<4;c++)if(choice.contacts[c]){
  assert(bits(choice.contacts[c])==1&&!(choice.contacts[c]&~ct[c]));assert(!(spent>>c&1));
  assert(!(matching_vertices&choice.contacts[c]));matching_vertices|=choice.contacts[c];contact_count++;
 }
 for(int e=0;e<(int)p.edges.size();e++)if(!((w.triangles|w.matching)>>e&1U)){
  auto[a,b]=p.edges[e];assert(w.q&((1U<<a)|(1U<<b)));
 }
 for(int c=0;c<4;c++)if(!(covered>>c&1))assert(!((ct[c]&~choice.contacts[c])&~w.q));
 assert(p.packs.count(w.triangles));assert(3*(int)p.packs.at(w.triangles).size()==bits(w.triangles));
 assert(choice.cost==(int)p.packs.at(w.triangles).size()+bits(w.q)-matching_count-contact_count);
}

void check_singleton(int n,const PrivateData&p,const std::array<Mask,4>&ct,const Choice&choice,const Interface&core,const std::array<Mask,12>&adj){
 check_choice(p,ct,choice,core.spent,core.covered);
 std::vector<Tri> triangles=p.packs.at(choice.private_witness.triangles);
 for(auto &t:triangles)for(int &v:t)v+=6;
 std::set<Edge> cover;auto put=[&](int a,int b){cover.insert(std::minmax(a,b));};
 for(auto t:triangles)for(int a=0;a<3;a++)for(int b=a+1;b<3;b++)put(t[a],t[b]);
 auto core_edges=link_core();for(int e=0;e<(int)core_edges.size();e++)if(core.matching>>e&1U){auto[a,b]=core_edges[e];triangles.push_back({0,a,b});put(a,b);}
 for(int v=1;v<6;v++)if(core.q>>v&1U)put(0,v);
 auto w=choice.private_witness;
 for(int e=0;e<(int)p.edges.size();e++)if(w.matching>>e&1U){auto[a,b]=p.edges[e];triangles.push_back({0,6+a,6+b});put(6+a,6+b);}
 for(int c=0;c<4;c++)if(choice.contacts[c]){int a=first(choice.contacts[c]);triangles.push_back({0,2+c,6+a});put(2+c,6+a);}
 for(int a=0;a<n;a++)if(w.q>>a&1U)put(0,6+a);
 std::set<Edge> used;
 for(auto e:cover)assert(adj[e.first]>>e.second&1U);
 for(auto t:triangles)for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){
  Edge e=std::minmax(t[i],t[j]);assert(adj[e.first]>>e.second&1U);assert(!used.count(e));used.insert(e);if(e.first!=0)assert(cover.count(e));
 }
 assert(cover.size()<=2*triangles.size());
 for(int a=1;a<6+n;a++)for(int b=a+1;b<6+n;b++)if(adj[a]>>b&1U)
  assert(cover.count({0,a})||cover.count({0,b})||cover.count({a,b}));
}

int main(int argc,char**argv){
 if(argc!=2)return 2;std::ifstream in(argv[1]);int number;in>>number;
 auto single=singleton_interfaces();long valid=0,singletons=0,residual=0,fail=0;std::array<long,7>by_order{};
 int worst=-100;int n;
 for(int g=0;g<number;g++){
  in>>n;assert(n>=0&&n<=6);std::array<Mask,6>adj{};for(int a=0;a<n;a++)in>>adj[a];PrivateData p(n,adj);
  std::vector<Mask> small{0},spikes;for(int a=0;a<n;a++)small.push_back(1U<<a);
  for(Mask m=0;m<=p.full;m++)if(bits(m)<=3)spikes.push_back(m);
  for(Mask a:small)for(Mask b:small)for(Mask c:small){
   if((!!a+!!b+!!c)<2||(a&b)||(a&c)||(b&c))continue;
   for(Mask d:spikes){std::array<Mask,4>ct{a,b,c,d};auto local=local_graph(n,adj,ct);
    if(!necessary_conditions(n,local))continue;valid++;by_order[n]++;auto profile=p.profile(ct);bool reduced=false;
    for(auto s:single)if(profile[16*s.spent+s.covered].cost+s.cost<=0){
     check_singleton(n,p,ct,profile[16*s.spent+s.covered],s,local);singletons++;reduced=true;break;
    }
    if(!reduced){residual++;auto v=profile[64];check_choice(p,ct,v,4,0);worst=std::max(worst,v.cost);if(v.cost>0)fail++;}
   }
  }
 }
 assert(in&&valid==singletons+residual);
 std::cout<<"{\"private_classes\":"<<number<<",\"singleton_interfaces\":"<<single.size()<<",\"admissible\":"<<valid
          <<",\"singleton_certificates\":"<<singletons<<",\"residual_transfer_certificates\":"<<residual
          <<",\"worst_transfer_cost\":"<<worst<<",\"failed\":"<<fail<<",\"by_private_order\":[";
 for(int i=0;i<7;i++){if(i)std::cout<<',';std::cout<<by_order[i];}std::cout<<"]}\n";
 return fail?1:0;
}
