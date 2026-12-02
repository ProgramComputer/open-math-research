// Reconstruct positive singleton certificates from graph hints only.
// Breadth-first triangle unions + forced residual matchings; every emitted
// certificate is independently expanded by the Python reviewer.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
using EdgeMask=uint32_t;
struct Graph {
  int n;
  vector<pair<int,int>>edges;
  vector<EdgeMask>triangles;
  vector<array<int,3>>vertices;
};
Graph link_graph(int site,const vector<int>&weights) {
  int index[6],degree[6]{},bit=0;
  for(int a=0;a<6;++a)for(int b=a+1;b<6;++b,++bit)if(site>>bit&1){++degree[a];++degree[b];}
  Graph g{5,{},{},{}};
  for(int v=0;v<6;++v)index[v]=(v<int(weights.size())||degree[v])?g.n++:-1;
  set<pair<int,int>> edges;
  for(int a=0;a<5;++a)for(int b=a+1;b<5;++b)edges.emplace(a,b);
  int core=0;
  for(int v=0;v<int(weights.size());++v)for(int j=0;j<weights[v];++j)edges.emplace(core++,index[v]);
  bit=0;
  for(int a=0;a<6;++a)for(int b=a+1;b<6;++b,++bit)if(site>>bit&1)edges.emplace(index[a],index[b]);
  g.edges.assign(edges.begin(),edges.end());
  if(g.edges.size()>=32)throw runtime_error("edge mask overflow");
  EdgeMask edge[11][11]{};
  for(int i=0;i<int(g.edges.size());++i){auto[a,b]=g.edges[i];edge[a][b]=edge[b][a]=EdgeMask{1}<<i;}
  for(int a=0;a<g.n;++a)for(int b=a+1;b<g.n;++b)for(int c=b+1;c<g.n;++c)
    if(edge[a][b]&&edge[a][c]&&edge[b][c]) {
      g.triangles.push_back(edge[a][b]|edge[a][c]|edge[b][c]);g.vertices.push_back({a,b,c});
    }
  return g;
}
struct Matching {
  array<unsigned,11>adj{};
  array<int,2048>memo;
  Matching(){memo.fill(-1);memo[0]=0;}
  int value(unsigned available) {
    int &answer=memo[available];if(answer>=0)return answer;
    int a=countr_zero(available);unsigned rest=available&(available-1);
    answer=value(rest);
    for(unsigned options=adj[a]&rest;options;options&=options-1) {
      unsigned b=options&-options;answer=max(answer,1+value(rest^b));
    }
    return answer;
  }
  vector<pair<int,int>> recover(unsigned available) {
    vector<pair<int,int>>edges;
    while(available) {
      int a=countr_zero(available);unsigned rest=available&(available-1);bool paired=false;
      for(unsigned choices=adj[a]&rest;choices;choices&=choices-1) {
        unsigned b=choices&-choices;
        if(value(available)==1+value(rest^b)) {
          edges.emplace_back(a,countr_zero(b));available=rest^b;paired=true;break;
        }
      }
      if(!paired)available=rest;
    }
    return edges;
  }
};
struct Packing {EdgeMask used;vector<int>triangles;};
bool finish(const Graph&g,const Packing&p,unsigned&Q,EdgeMask&M) {
  Matching matching;
  for(int j=0;j<int(g.edges.size());++j)if(!(p.used>>j&1)) {
    auto[a,b]=g.edges[j];matching.adj[a]|=1U<<b;matching.adj[b]|=1U<<a;
  }
  unsigned full=(1U<<g.n)-1;
  for(int size=0;size+int(p.triangles.size())<=g.n/2;++size)
    for(unsigned q=0;q<=full;++q)if(popcount(q)==size) {
      unsigned outside=full^q,forced_vertices=0;bool valid=true;
      for(unsigned todo=outside;todo;todo&=todo-1) {
        int a=countr_zero(todo);unsigned neighbors=matching.adj[a]&outside;
        if(popcount(neighbors)>1){valid=false;break;}
        if(neighbors)forced_vertices|=1U<<a;
      }
      if(!valid)continue;
      unsigned available=full^forced_vertices;
      if(popcount(forced_vertices)/2+matching.value(available)<size+int(p.triangles.size()))continue;
      Q=q;M=0;
      for(int j=0;j<int(g.edges.size());++j)if(!(p.used>>j&1)) {
        auto[a,b]=g.edges[j];if((outside>>a&1)&&(outside>>b&1))M|=EdgeMask{1}<<j;
      }
      for(auto[a,b]:matching.recover(available)) {
        auto e=find(g.edges.begin(),g.edges.end(),make_pair(a,b));
        if(e==g.edges.end())throw runtime_error("matching edge absent");M|=EdgeMask{1}<<distance(g.edges.begin(),e);
      }
      return true;
    }
  return false;
}
int main() {
  int id,sig,site,k,done=0;
  while(cin>>id>>sig>>site>>k) {
    vector<int>weights(k);for(int&w:weights)cin>>w;
    Graph graph=link_graph(site,weights);
    vector<Packing>level{{0,{}}};unordered_set<EdgeMask>seen{0};bool found=false;
    for(int size=0;size<=graph.n/2&&!level.empty()&&!found;++size) {
      vector<Packing>next;
      for(const auto&p:level) {
        unsigned q=0;EdgeMask m=0;
        if(finish(graph,p,q,m)) {
          cout<<id<<' '<<q<<' '<<m<<' '<<p.triangles.size();
          for(int t:p.triangles){auto[a,b,c]=graph.vertices[t];cout<<' '<<a+16*b+256*c;}
          cout<<'\n';found=true;break;
        }
        if(size==graph.n/2)continue;
        for(int t=0;t<int(graph.triangles.size());++t)if(!(p.used&graph.triangles[t])) {
          EdgeMask used=p.used|graph.triangles[t];if(!seen.insert(used).second)continue;
          auto selected=p.triangles;selected.push_back(t);next.push_back({used,std::move(selected)});
        }
      }
      level=std::move(next);
    }
    if(!found){cerr<<"no positive certificate for hint "<<id<<' '<<sig<<' '<<site<<'\n';return 1;}
    ++done;
  }
  cerr<<"positive singleton certificates reconstructed "<<done<<'\n';
}
