// Independent matching-first enumeration of every admissible paw side.
// No source imports from the producer. Input: n and a short graph6 record.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <string>
#include <utility>
#include <vector>

using Vector = std::array<int,128>;

struct PrivateGraph {
  int n;
  std::vector<std::pair<int,int>> edges;
  std::vector<int> degree;
  std::map<int,std::vector<int>> cover_cache;

  const std::vector<int>& covers_with_forced_vertices(int removed) {
    auto found=cover_cache.find(removed);
    if(found!=cover_cache.end()) return found->second;
    std::vector<int> costs(1<<n,99);
    for(int q=0;q<(1<<n);++q) {
      bool covers=true;
      for(unsigned i=0;i<edges.size();++i) {
        auto [a,b]=edges[i];
        if(!(removed&(1<<i)) && !(q&(1<<a)) && !(q&(1<<b))) {
          covers=false;break;
        }
      }
      if(covers)costs[q]=__builtin_popcount((unsigned)q);
    }
    // Superset minima: minimum vertex-cover cardinality containing q.
    for(int v=0;v<n;++v)for(int q=0;q<(1<<n);++q)
      if(!(q&(1<<v)))costs[q]=std::min(costs[q],costs[q|(1<<v)]);
    return cover_cache.emplace(removed,std::move(costs)).first->second;
  }
};

std::array<int,64> profile(PrivateGraph& graph,
                         const std::vector<std::pair<int,int>>& contacts) {
  int n=graph.n, count=graph.edges.size();
  std::vector<std::pair<int,int>> edges=graph.edges;
  for(auto [v,tip]:contacts)edges.push_back({v,n+tip});
  std::vector<std::vector<std::pair<int,int>>> neighbors(n+3);
  for(unsigned i=0;i<edges.size();++i) {
    auto [a,b]=edges[i];
    neighbors[a].push_back({b,i});neighbors[b].push_back({a,i});
  }
  std::array<int,64> result;result.fill(99);
  std::function<void(int,int,int,int,int)> visit;
  visit=[&](int available,int selected,int internal,int tips,int size) {
    if(!available) {
      const auto& covers=graph.covers_with_forced_vertices(internal);
      for(int covered=0;covered<8;++covered) {
        int forced=0;
        for(unsigned k=0;k<contacts.size();++k) {
          auto [v,tip]=contacts[k];
          if(!(covered&(1<<tip)) && !(selected&(1<<(count+k))))forced|=1<<v;
        }
        int value=covers[forced]-size;
        for(int spent=0;spent<8;++spent)if(!(spent&tips))
          result[spent*8+covered]=std::min(result[spent*8+covered],value);
      }
      return;
    }
    int v=__builtin_ctz((unsigned)available), rest=available^(1<<v);
    visit(rest,selected,internal,tips,size);
    for(auto [w,index]:neighbors[v])if(rest&(1<<w)) {
      int next_tips=tips;
      if(v>=n)next_tips|=1<<(v-n);
      if(w>=n)next_tips|=1<<(w-n);
      visit(rest^(1<<w),selected|(1<<index),
            internal|(index<count?(1<<index):0),next_tips,size+1);
    }
  };
  visit((1<<(n+3))-1,0,0,0,0);
  return result;
}

int main(int argc,char** argv) {
  if(argc!=2)return 2;
  std::ifstream input(argv[1]);
  std::map<Vector,long> classes;
  std::array<long,7> admitted{}, contact_admitted{};
  int n;std::string record;
  while(input>>n>>record) {
    assert(n>=0&&n<=6&&int(record[0])-63==n);
    PrivateGraph graph;graph.n=n;graph.degree.assign(n,0);
    int k=0;
    for(int b=1;b<n;++b)for(int a=0;a<b;++a,++k)
      if((int(record[1+k/6])-63)&(1<<(5-k%6))) {
        graph.edges.push_back({a,b});++graph.degree[a];++graph.degree[b];
      }
    std::vector<int> singleton{0}, doubleton{0};
    for(int mask=1;mask<(1<<n);++mask) {
      int size=__builtin_popcount((unsigned)mask);
      if(size<=1)singleton.push_back(mask);
      if(size<=2)doubleton.push_back(mask);
    }
    for(int c0:singleton)for(int c1:singleton)for(int c2:doubleton) {
      int reached=c0|c1|c2;
      bool admissible=true;
      std::vector<std::pair<int,int>> contacts;
      for(int v=0;v<n;++v) {
        int added=((c0>>v)&1)+((c1>>v)&1)+((c2>>v)&1);
        if(graph.degree[v]+added>4)admissible=false;
        for(int tip=0;tip<3;++tip) {
          int mask=tip==0?c0:(tip==1?c1:c2);
          if(mask&(1<<v))contacts.push_back({v,tip});
        }
      }
      if(!admissible)continue;
      int previous=-1;
      while(previous!=reached) {
        previous=reached;
        for(auto [a,b]:graph.edges)
          if(reached&((1<<a)|(1<<b)))reached|=(1<<a)|(1<<b);
      }
      if(reached!=(1<<n)-1)continue;
      ++admitted[n];
      Vector key;key.fill(99);
      auto ordinary=profile(graph,contacts);
      std::copy(ordinary.begin(),ordinary.end(),key.begin());
      if(c0&&c0==c1) {
        ++contact_admitted[n];
        std::vector<std::pair<int,int>> rest;
        for(auto [v,tip]:contacts)
          if(!(tip<=1&&(c0&(1<<v))))rest.push_back({v,tip});
        auto contact=profile(graph,rest);
        std::copy(contact.begin(),contact.end(),key.begin()+64);
      }
      ++classes[key];
    }
  }
  for(int n=0;n<=6;++n)std::cerr<<n<<' '<<admitted[n]<<' '<<contact_admitted[n]<<'\n';
  for(auto& [key,count]:classes) {
    std::cout<<count;
    for(int value:key)std::cout<<' '<<value;
    std::cout<<'\n';
  }
}
