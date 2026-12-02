// Positive domination witnesses for every retained site and every D8 image.
// No frontier or antichain algorithm is trusted; each witness is checked in
// every coordinate after an inverted-bitset search finds it.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Row=array<signed char,256>;
void need(bool b,const char*s){if(!b)throw runtime_error(s);}
struct Hash{size_t operator()(const Row&r)const{
  uint64_t h=1469598103934665603ULL;
  for(int v:r){h^=unsigned(v+8);h*=1099511628211ULL;}return h;
}};
int main(int argc,char**argv){
  need(argc==3||argc==4,"arguments: prices maximal-sites [dominators]");
  ifstream input(argv[1]),maximal(argv[2]);
  map<array<int,5>,Row> sites;string line;
  while(getline(input,line)){
    istringstream in(line);array<int,5> key;for(int&v:key)in>>v;
    int removed;in>>removed;if(removed)continue;
    Row row;int v;for(auto&c:row){need(bool(in>>v)&&abs(v)<=8,"input price");c=v;}
    need(sites.emplace(key,row).second,"duplicate input site");
  }
  vector<array<int,256>> actions;
  array<int,4> p{0,1,2,3};set<pair<int,int>> missing{{0,1},{0,2},{1,2},{0,3}};
  do{
    set<pair<int,int>> images;for(auto[a,b]:missing)images.insert(minmax(p[a],p[b]));
    if(images!=missing)continue;
    array<int,16> transform{};
    for(int mask=0;mask<16;++mask)for(int b=0;b<4;++b)if(mask>>b&1)transform[mask]|=1<<p[b];
    array<int,256> action{};
    for(int f=0;f<16;++f)for(int r=0;r<16;++r)action[16*f+r]=16*transform[f]+transform[r];
    actions.push_back(action);
  }while(next_permutation(p.begin(),p.end()));
  need(actions.size()==2,"paw automorphism order");
  vector<Row> maxima;
  unordered_map<Row,int,Hash> exact;
  while(getline(maximal,line)){
    istringstream in(line);array<int,5> key;for(int&v:key)in>>v;int h;in>>h;
    need(0<=h&&h<2&&sites.count(key),"maximal site identity");
    Row row;int v;
    if(in>>v){
      need(abs(v)<=8,"maximal price");row[0]=v;
      for(int j=1;j<256;++j){need(bool(in>>v)&&abs(v)<=8,"maximal price");row[j]=v;}
    }else for(int j=0;j<256;++j)row[j]=sites.at(key)[actions[h][j]];
    for(int j=0;j<256;++j)need(row[j]==sites.at(key)[actions[h][j]],"maximal row transport");
    need(exact.emplace(row,maxima.size()).second,"duplicate maximal row");
    maxima.push_back(row);
  }
  int n=maxima.size(),words=(n+63)/64;
  long frozen_witnesses=0;
  if(argc==4){
    ifstream frozen(argv[3]);set<array<int,5>> seen;
    while(getline(frozen,line)){
      istringstream in(line);array<int,5> key;for(int&v:key)need(bool(in>>v),"frozen site key");
      need(sites.count(key)&&seen.insert(key).second,"unknown/duplicate frozen site");
      for(int h=0;h<2;++h){
        int chosen;need(bool(in>>chosen)&&0<=chosen&&chosen<n,"frozen dominating index");
        for(int j=0;j<256;++j)need(maxima[chosen][j]>=sites.at(key)[actions[h][j]],"invalid frozen dominating row");
        ++frozen_witnesses;
      }
      int excess;need(!(in>>excess),"extra frozen witness data");
    }
    need(seen.size()==sites.size(),"frozen domination list incomplete");
  }
  vector<vector<vector<uint64_t>>> conditions(256,vector<vector<uint64_t>>(17,vector<uint64_t>(words)));
  array<array<int,17>,256> counts{};
  for(int i=0;i<n;++i)for(int j=0;j<256;++j)for(int t=-8;t<=maxima[i][j];++t){
    conditions[j][t+8][i/64]|=uint64_t(1)<<(i%64);++counts[j][t+8];
  }
  unordered_map<Row,int,Hash> witnessed;
  long oriented=0,searched=0,coordinate_checks=0;
  uint64_t witness_checksum=1469598103934665603ULL;
  for(auto&[key,source]:sites)for(auto&action:actions){
    ++oriented;Row row;for(int j=0;j<256;++j)row[j]=source[action[j]];
    int chosen=-1;
    if(auto it=witnessed.find(row);it!=witnessed.end())chosen=it->second;
    else if(auto it=exact.find(row);it!=exact.end())chosen=it->second;
    else{
      ++searched;vector<pair<int,int>> order;
      for(int j=0;j<256;++j)if(counts[j][row[j]+8]<n)order.emplace_back(counts[j][row[j]+8],j);
      sort(order.begin(),order.end());
      vector<uint64_t> candidates(words,~uint64_t(0));
      if(n%64)candidates.back()=(uint64_t(1)<<(n%64))-1;
      for(auto[number,j]:order){
        auto&bound=conditions[j][row[j]+8];
        for(int w=0;w<words;++w)candidates[w]&=bound[w];
        int first=-1;for(int w=0;w<words;++w)if(candidates[w]){first=64*w+countr_zero(candidates[w]);break;}
        need(first>=0,"uncovered oriented profile");
        bool good=true;for(int k=0;k<256;++k)if(maxima[first][k]<row[k]){good=false;break;}
        if(good){chosen=first;break;}
      }
      need(chosen>=0,"no domination witness");
    }
    for(int j=0;j<256;++j){need(maxima[chosen][j]>=row[j],"invalid domination witness");++coordinate_checks;}
    witnessed.try_emplace(row,chosen);
    witness_checksum^=unsigned(chosen);witness_checksum*=1099511628211ULL;
  }
  cout<<sites.size()<<' '<<actions.size()<<' '<<maxima.size()<<' '<<oriented<<' '
      <<witnessed.size()<<' '<<searched<<' '<<coordinate_checks<<' '<<witness_checksum<<' '
      <<frozen_witnesses<<'\n';
}
