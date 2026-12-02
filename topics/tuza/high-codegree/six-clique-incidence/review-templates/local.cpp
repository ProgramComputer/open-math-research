// Independent Q-first site certificate oracle and literal labelled domains.
// No producer source, profile table, or singleton verdict is imported.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
struct Signature {vector<int>w;vector<pair<int,int>>states;vector<int>worst,arg;long labelled=0,dropped=0;};
array<pair<int,int>,15> edges;
array<int,15> edge_vertices;
array<int,64> touch;
vector<int> triangles;
array<array<int8_t,32768>,64> memo;
int triangle_cover(int graph,int q) {
  int8_t &saved=memo[q][graph];if(saved>=0)return saved;
  int mandatory=graph&~touch[q];if(!mandatory)return saved=0;
  int edge=mandatory&-mandatory,answer=99;
  for(int t:triangles)if((t&edge)&&(t&graph)==t)
    answer=min(answer,1+triangle_cover(graph^t,q));
  return saved=min(answer,99);
}
struct Matching{int edges,vertices,size;};
int matching_size(int graph,int vertices,array<int,64>&cache) {
  int &answer=cache[vertices];if(answer>=0)return answer;
  int a=countr_zero(unsigned(vertices)),rest=vertices&~(1<<a);
  answer=matching_size(graph,rest,cache);
  for(int i=0;i<15;++i)if((graph>>i&1)&&((edge_vertices[i]>>a)&1)) {
    int b=edge_vertices[i]^(1<<a);if(rest&b)answer=max(answer,1+matching_size(graph,rest^b,cache));
  }
  return answer;
}
int main() {
  int bit[6][6]{},index=0;
  for(int a=0;a<6;++a)for(int b=a+1;b<6;++b) {
    edges[index]={a,b};edge_vertices[index]=(1<<a)|(1<<b);bit[a][b]=1<<index++;
  }
  for(int q=0;q<64;++q)for(int i=0;i<15;++i)if(edge_vertices[i]&q)touch[q]|=1<<i;
  for(int a=0;a<6;++a)for(int b=a+1;b<6;++b)for(int c=b+1;c<6;++c)
    triangles.push_back(bit[a][b]|bit[a][c]|bit[b][c]);
  for(auto &row:memo)row.fill(-1);
  int count;cin>>count;vector<Signature>sigs(count);
  for(auto &sig:sigs) {
    int k,n;cin>>k;sig.w.resize(k);for(int &w:sig.w)cin>>w;cin>>n;
    sig.states.resize(n);for(auto &[f,r]:sig.states)cin>>f>>r;
    sig.worst.assign(n,-99);sig.arg.assign(n,-1);
  }
  vector<array<bool,32768>> removed(count);
  int hints;cin>>hints;
  while(hints--) {
    int id,graph;cin>>id>>graph;
    array<int,6>p{0,1,2,3,4,5},weight{};
    copy(sigs[id].w.begin(),sigs[id].w.end(),weight.begin());
    do {
      bool preserves=true;for(int v=0;v<6;++v)preserves&=weight[v]==weight[p[v]];
      if(!preserves)continue;
      int image=0;
      for(int j=0;j<15;++j)if(graph>>j&1) {
        auto[a,b]=edges[j];a=p[a];b=p[b];if(a>b)swap(a,b);
        auto found=find(edges.begin(),edges.end(),make_pair(a,b));
        image|=1<<distance(edges.begin(),found);
      }
      removed[id][image]=true;
    }while(next_permutation(p.begin(),p.end()));
  }
  long graphs=0,full_certificates=0,partial_certificates=0;
  for(int graph=0;graph<32768;++graph) {
    array<int,6>degree{};for(int i=0;i<15;++i)if(graph>>i&1) {
      auto [a,b]=edges[i];++degree[a];++degree[b];
    }
    vector<int> applicable;
    for(int id=0;id<count;++id) {
      auto &sig=sigs[id];bool good=true;int k=sig.w.size();
      for(int v=0;v<6;++v) {
        if(v<k)good&=(2<=sig.w[v]+degree[v]&&sig.w[v]+degree[v]<=5);
        else good&=degree[v]!=1;
      }
      if(good){++sig.labelled;if(removed[id][graph])++sig.dropped;else applicable.push_back(id);}
    }
    if(applicable.empty())continue;++graphs;
    vector<Matching> matchings{{0,0,0}};
    for(int i=0;i<15;++i)if(graph>>i&1) {
      int previous=matchings.size();
      for(int j=0;j<previous;++j)if(!(matchings[j].vertices&edge_vertices[i]))
        matchings.push_back({matchings[j].edges|(1<<i),matchings[j].vertices|edge_vertices[i],matchings[j].size+1});
    }
    array<int,4096> full,witness_q,witness_matching;full.fill(99);
    witness_q.fill(-1);witness_matching.fill(-1);
    for(int q=0;q<64;++q)for(auto m:matchings) {
      int t=triangle_cover(graph^m.edges,q);
      if(t==99)continue;
      int state=m.vertices*64+q,value=t+popcount(unsigned(q))-m.size;
      if(value<full[state]){full[state]=value;witness_q[state]=q;witness_matching[state]=m.edges;}
    }
    for(int bit=1;bit<64;bit*=2)for(int free=0;free<64;++free)for(int q=0;q<64;++q) {
      int state=free*64+q;
      auto improve=[&](int source){if(full[source]<full[state]) {
        full[state]=full[source];witness_q[state]=witness_q[source];
        witness_matching[state]=witness_matching[source];
      }};
      if(free&bit)improve((free^bit)*64+q);
      if(!(q&bit))improve(free*64+(q^bit));
    }
    array<int,64> matching_cache;matching_cache.fill(-1);matching_cache[0]=0;
    for(int id:applicable) {
      auto &sig=sigs[id];int pages=(1<<sig.w.size())-1;
      for(int state=0;state<int(sig.states.size());++state) {
        auto [free,required]=sig.states[state];
        int all_free=free|(63^pages);
        int partial=popcount(unsigned((pages^free)|required))
                    -matching_size(graph,free&required,matching_cache);
        int state_index=all_free*64+required;
        int value=min(full[state_index],partial);
        if(full[state_index]<=partial) {
          ++full_certificates;
          int q=witness_q[state_index],matching=witness_matching[state_index];
          if(q<0||matching<0||(q&required)!=required||(matching&~graph))throw runtime_error("bad full witness");
          int occupied=0;
          for(int edge=0;edge<15;++edge)if(matching>>edge&1) {
            if(occupied&edge_vertices[edge])throw runtime_error("nonmatching full witness");
            occupied|=edge_vertices[edge];
          }
          if(occupied&~all_free)throw runtime_error("spent spoke reused");
          int rest=graph^matching,packed=0;
          while(int mandatory=rest&~touch[q]) {
            int edge=mandatory&-mandatory,chosen=0;
            for(int triangle:triangles)if((triangle&edge)&&(triangle&rest)==triangle
                 &&triangle_cover(rest,q)==1+triangle_cover(rest^triangle,q)){chosen=triangle;break;}
            if(!chosen)throw runtime_error("missing triangle witness");
            rest^=chosen;++packed;
          }
          if(packed+popcount(unsigned(q))-popcount(unsigned(matching))!=value)
            throw runtime_error("full witness cost mismatch");
        }else {
          ++partial_certificates;
          int selected=(pages^free)|required,available=free&required;
          int remaining=available,occupied=0,matched=0;
          while(remaining) {
            int a=countr_zero(unsigned(remaining)),rest=remaining&~(1<<a),chosen=0;
            for(int edge=0;edge<15;++edge)if((graph>>edge&1)&&(edge_vertices[edge]>>a&1)) {
              int b=edge_vertices[edge]^(1<<a);
              if((rest&b)&&matching_size(graph,remaining,matching_cache)==1+matching_size(graph,rest^b,matching_cache)) {
                chosen=b;occupied|=edge_vertices[edge];++matched;break;
              }
            }
            remaining=rest^chosen;
          }
          if((occupied&~selected)||(occupied&~available)
                ||popcount(unsigned(selected))-matched!=value)
            throw runtime_error("partial witness cost mismatch");
        }
        if(value>sig.worst[state]){sig.worst[state]=value;sig.arg[state]=graph;}
      }
    }
  }
  cout<<count<<' '<<full_certificates<<' '<<partial_certificates<<'\n';
  for(int id=0;id<count;++id) {
    auto &sig=sigs[id];cout<<id<<' '<<sig.labelled<<' '<<sig.dropped<<' '<<sig.states.size()<<'\n';
    for(int state=0;state<int(sig.states.size());++state) {
      auto [f,r]=sig.states[state];cout<<f<<' '<<r<<' '<<sig.worst[state]<<' '<<sig.arg[state]<<'\n';
    }
  }
  cerr<<"distinct labelled site graphs used "<<graphs<<'\n';
}
