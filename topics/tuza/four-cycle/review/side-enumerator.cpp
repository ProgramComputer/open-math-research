#include <array>
#include <algorithm>
#include <fstream>
#include <iostream>
#include <vector>
#include <utility>
using namespace std;
using Profile=array<int,256>;
using Edge=pair<int,int>;
int pc(unsigned x){return __builtin_popcount(x);}
struct Matching {unsigned vertices,edges;int size;};
vector<Matching> matchings(const vector<Edge>& edges){
 vector<Matching> result={{0,0,0}};
 for(unsigned i=0;i<edges.size();i++){
  auto [a,b]=edges[i];unsigned vertices=(1u<<a)|(1u<<b);
  unsigned old=result.size();
  for(unsigned j=0;j<old;j++)if(!(result[j].vertices&vertices))
   result.push_back({result[j].vertices|vertices,result[j].edges|(1u<<i),result[j].size+1});
 }
 return result;
}
vector<unsigned> triangle_packings(int n,const vector<Edge>& edges){
 vector<unsigned> pack={0};
 for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){
  unsigned triangle=0;
  for(unsigned i=0;i<edges.size();i++)
   if(edges[i]==Edge(a,b)||edges[i]==Edge(a,c)||edges[i]==Edge(b,c))triangle|=1u<<i;
  if(pc(triangle)!=3)continue;
  unsigned old=pack.size();
  for(unsigned j=0;j<old;j++)if(!(pack[j]&triangle))pack.push_back(pack[j]|triangle);
  sort(pack.begin(),pack.end());pack.erase(unique(pack.begin(),pack.end()),pack.end());
 }
 return pack;
}
bool admissible(int n,const array<unsigned,6>& adj,const array<int,4>& contact){
 unsigned reached=0;
 for(int a:contact)if(a>=0)reached|=1u<<a;
 while(true){unsigned next=reached;for(int a=0;a<n;a++)if(reached>>a&1)next|=adj[a];if(next==reached)break;reached=next;}
 if(reached!=(1u<<n)-1)return false;
 array<unsigned,12> graph{};
 auto edge=[&](int a,int b){graph[a]|=1u<<b;graph[b]|=1u<<a;};
 edge(0,1);
 for(int c=0;c<4;c++){edge(0,c+2);edge(1,c+2);edge(c+2,2+(c+1)%4);}
 for(int a=0;a<n;a++){
  edge(0,a+6);
  for(int b=a+1;b<n;b++)if(adj[a]>>b&1)edge(a+6,b+6);
 }
 for(int c=0;c<4;c++)if(contact[c]>=0)edge(c+2,contact[c]+6);
 for(int a=0;a<n;a++)if(pc(adj[a])+count(contact.begin(),contact.end(),a)>4)return false;
 for(int a=0;a<n+6;a++)for(int b=a+1;b<n+6;b++)if(graph[a]>>b&1){
  unsigned common=graph[a]&graph[b];
  if(pc(common)>4 || (a==0 && pc(common)<2))return false;
  if(pc(common)==4){
   int sum=0;for(int v=0;v<n+6;v++)if(common>>v&1)sum+=pc(graph[v]&common);
   if(sum>8)return false;
  }
 }
 return true;
}
Profile direct_profile(int n,const vector<Edge>& internal,const vector<unsigned>& packs,const array<int,4>& contact){
 Profile raw;raw.fill(99);
 for(unsigned removed:packs){
  vector<Edge> edges;
  for(unsigned j=0;j<internal.size();j++)if(!(removed>>j&1))edges.push_back(internal[j]);
  unsigned residual_size=edges.size();
  array<int,4> ci;ci.fill(-1);
  for(int c=0;c<4;c++)if(contact[c]>=0){ci[c]=edges.size();edges.push_back({contact[c],n+c});}
  array<unsigned,64> covered{};
  for(int q=0;q<1<<n;q++)for(unsigned j=0;j<residual_size;j++)
   if((q>>edges[j].first&1)||(q>>edges[j].second&1))covered[q]|=1u<<j;
  unsigned all_internal=(1u<<residual_size)-1;
  for(auto m:matchings(edges)){
   unsigned spent=(m.vertices>>n)&15;
   for(int q=0;q<1<<n;q++){
    if(all_internal&~(covered[q]|m.edges))continue;
    unsigned required=0;
    for(int c=0;c<4;c++)if(ci[c]>=0 && !(q>>contact[c]&1) && !(m.edges>>ci[c]&1))required|=1u<<c;
    raw[16*spent+required]=min(raw[16*spent+required],pc(removed)/3+pc(q)-m.size);
   }
  }
 }
 // Subset minimum: raw only records actually used contacts and actually required covers.
 for(int bit=0;bit<8;bit++)for(int state=0;state<256;state++)
  if(state>>bit&1)raw[state]=min(raw[state],raw[state^(1<<bit)]);
 Profile result;
 for(int state=0;state<256;state++)result[state]=raw[state^240];
 return result;
}
int main(){
 int graph_count,single_count,pair_count;
 if(!(cin>>graph_count>>single_count>>pair_count))return 1;
 vector<pair<int,int>> singles(single_count);
 for(auto &[s,cost]:singles)cin>>s>>cost;
 vector<array<int,3>> cores(pair_count);
 for(auto &row:cores)for(auto &v:row)cin>>v;
 vector<Profile> frontier;
 int n,total=0,single=0,remaining=0;
 for(int gi=0;gi<graph_count;gi++){
  cin>>n;array<unsigned,6> adj{};for(int a=0;a<n;a++)cin>>adj[a];
  vector<Edge> internal;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if(adj[a]>>b&1)internal.push_back({a,b});
  auto packs=triangle_packings(n,internal);array<int,4> contact;
  for(contact[0]=-1;contact[0]<n;contact[0]++)for(contact[1]=-1;contact[1]<n;contact[1]++)
  for(contact[2]=-1;contact[2]<n;contact[2]++)for(contact[3]=-1;contact[3]<n;contact[3]++){
   if(!admissible(n,adj,contact))continue;
   total++;auto p=direct_profile(n,internal,packs,contact);
   bool success=false;for(auto [s,d]:singles)if(p[s]+d<=0){success=true;break;}
   if(success){single++;continue;}
   remaining++;
   for(auto &w:frontier){
    bool dominates=true;for(int i=0;i<256;i++)if(w[i]<p[i]){dominates=false;break;}
    if(dominates){success=true;break;}
   }
   if(success)continue;
   frontier.erase(remove_if(frontier.begin(),frontier.end(),[&](const Profile &w){
    for(int i=0;i<256;i++)if(p[i]<w[i])return false;
    return true;
   }),frontier.end());
   frontier.push_back(p);
  }
 }
 if(!cin)return 1;
 int worst=-99,uncovered=0;
 for(const auto &p:frontier)for(const auto &q:frontier){
  int best=99;for(const auto &t:cores)best=min(best,t[2]+p[t[0]]+q[t[1]]);
  worst=max(worst,best);if(best>0)uncovered++;
 }
 cout<<"{\"private_classes\":"<<graph_count<<",\"side_patterns\":"<<total
     <<",\"singleton\":"<<single<<",\"remaining\":"<<remaining
     <<",\"full_coordinate_frontier\":"<<frontier.size()<<",\"core_templates\":"<<pair_count
     <<",\"ordered_pairs\":"<<frontier.size()*frontier.size()
     <<",\"worst_deficit\":"<<worst<<",\"uncovered_ordered_pairs\":"<<uncovered<<"}\n";
 return uncovered?1:0;
}
