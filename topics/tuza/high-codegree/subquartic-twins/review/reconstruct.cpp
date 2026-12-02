// Independent reconstruction: maximize degree-two bipartite subgraphs over cuts.
// Such a subgraph is a disjoint union of paths and even cycles, hence the union
// of two edge-disjoint matchings. No producer code or certificates are used.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Edge = std::pair<int,int>;
using U64 = std::uint64_t;
struct Flow {
  int capacity[12][12]{};
  int value=0;
  void add(int a,int b,int c) { capacity[a][b]=c; }
  bool reach(int target) {
    while(value<target) {
      int parent[12]; std::fill(parent,parent+12,-1); parent[10]=10;
      int queue[12],start=0,end=1; queue[0]=10;
      while(start<end && parent[11]<0) {
        int a=queue[start++];
        for(int b=0;b<12;b++) if(capacity[a][b]>0 && parent[b]<0) {
          parent[b]=a; queue[end++]=b;
        }
      }
      if(parent[11]<0) return false;
      int amount=target-value;
      for(int a=11;a!=10;a=parent[a]) amount=std::min(amount,capacity[parent[a]][a]);
      for(int a=11;a!=10;a=parent[a]) {
        capacity[parent[a]][a]-=amount; capacity[a][parent[a]]+=amount;
      }
      value+=amount;
    }
    return true;
  }
};
int population(unsigned x) { return __builtin_popcount(x); }
std::vector<Edge> decode(const std::string& record) {
  if(record.size()!=9 || record[0]!='I') throw std::runtime_error("not order-ten graph6");
  std::vector<Edge> result;
  int bit=0;
  for(int b=1;b<10;b++) for(int a=0;a<b;a++,bit++)
    if((record[1+bit/6]-63)&(1<<(5-bit%6))) result.emplace_back(a,b);
  return result;
}
U64 encode(const std::vector<Edge>& edges) {
  U64 result=0;
  for(auto [a,b]:edges) { if(a>b) std::swap(a,b); result|=U64(1)<<(b*(b-1)/2+a); }
  return result;
}
bool build(const std::vector<Edge>& edges,unsigned removed,
           std::vector<Edge>& first,std::vector<Edge>& second) {
  std::vector<int> vertices;
  std::vector<Edge> residual;
  for(int a=0;a<10;a++) if(!(removed>>a&1)) vertices.push_back(a);
  for(auto edge:edges) if(!((removed>>edge.first|removed>>edge.second)&1)) residual.push_back(edge);
  int n=vertices.size(),target=(int(residual.size())+2*population(removed))/2;
  if(target>2*(n/2) || target>int(residual.size())) return false;
  std::vector<unsigned> cuts;
  for(unsigned m=0;m<(1u<<n);m++) if(m&1) {
    if(2*std::min(population(m),n-population(m))>=target) cuts.push_back(m);
  }
  // Try cuts having many crossing edges first. This affects runtime only.
  auto score=[&](unsigned m) {
    unsigned cut=0; for(int i=0;i<n;i++) if(m>>i&1) cut|=1u<<vertices[i];
    int count=0; for(auto [a,b]:residual) count+=((cut>>a)^(cut>>b))&1;
    return count;
  };
  std::stable_sort(cuts.begin(),cuts.end(),[&](unsigned a,unsigned b){return score(a)>score(b);});
  for(unsigned m:cuts) {
    unsigned cut=0; for(int i=0;i<n;i++) if(m>>i&1) cut|=1u<<vertices[i];
    Flow flow;
    for(int a:vertices) if(cut>>a&1) flow.add(10,a,2); else flow.add(a,11,2);
    std::vector<Edge> crossing;
    for(auto [a,b]:residual) if(((cut>>a)^(cut>>b))&1) {
      if(!(cut>>a&1)) std::swap(a,b);
      flow.add(a,b,1); crossing.emplace_back(a,b);
    }
    if(int(crossing.size())<target || !flow.reach(target)) continue;
    std::vector<Edge> chosen;
    for(auto [a,b]:crossing) if(flow.capacity[b][a]) chosen.emplace_back(std::min(a,b),std::max(a,b));
    if(int(chosen.size())!=target) throw std::runtime_error("flow extraction");
    // Color each path/even-cycle alternately. Edges may have opposite ordering
    // from flow arcs; the coloring uses only the resulting undirected graph.
    std::vector<int> incident[10];
    for(int i=0;i<int(chosen.size());i++) {
      auto [a,b]=chosen[i]; incident[a].push_back(i); incident[b].push_back(i);
    }
    std::vector<int> color(chosen.size(),-1);
    for(int seed=0;seed<int(chosen.size());seed++) if(color[seed]<0) {
      std::vector<int> queue{seed}; color[seed]=0;
      for(unsigned pos=0;pos<queue.size();pos++) {
        int edge=queue[pos]; auto [a,b]=chosen[edge];
        for(int v:{a,b}) for(int next:incident[v]) if(next!=edge) {
          if(color[next]<0) { color[next]=1-color[edge]; queue.push_back(next); }
          else if(color[next]==color[edge]) throw std::runtime_error("nonbipartite flow component");
        }
      }
    }
    first.clear(); second.clear();
    for(int i=0;i<int(chosen.size());i++) (color[i]?second:first).push_back(chosen[i]);
    return true;
  }
  return false;
}
int main() {
  std::string record;
  while(std::cin>>record) {
    auto edges=decode(record); int degree[10]{};
    for(auto [a,b]:edges) { degree[a]++; degree[b]++; }
    if(*std::max_element(degree,degree+10)>4) throw std::runtime_error("degree above four");
    if(edges.empty()) { std::cout<<record<<"\t0\t0\t0\n"; continue; }
    bool found=false;
    for(int size=1;size<=2 && !found;size++) for(unsigned z=1;z<1024 && !found;z++) {
      if(population(z)!=size) continue;
      std::vector<Edge> first,second;
      if(build(edges,z,first,second)) {
        std::cout<<record<<'\t'<<z<<'\t'<<encode(first)<<'\t'<<encode(second)<<'\n';
        found=true;
      }
    }
    if(!found) { std::cerr<<"FAIL "<<record<<'\n'; return 1; }
  }
}
