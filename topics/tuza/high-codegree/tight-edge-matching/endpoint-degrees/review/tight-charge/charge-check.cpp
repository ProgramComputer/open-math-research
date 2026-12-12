#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <numeric>
#include <tuple>
#include <vector>

using namespace std;
using Mask = unsigned;
int main() {
  for (int p=0; p<=5; ++p) {
    vector<pair<int,int>> edges;
    for (int x=0;x<p;++x) for (int y=x+1;y<p;++y) edges.emplace_back(x,y);
    vector<bool> seen(1U<<edges.size());
    vector<Mask> aRows,bRows;
    for(Mask m=0;m<(1U<<p);++m) {
      if(popcount(m)<=2) aRows.push_back(m);
      if(popcount(m)<=1) bRows.push_back(m);
    }
    int best=-1,classes=0;
    tuple<Mask,Mask,Mask,Mask,Mask,Mask> witness;
    for(Mask graph=0;graph<seen.size();++graph) {
      if (seen[graph]) continue;
      ++classes;
      vector<int> perm(p); iota(perm.begin(),perm.end(),0);
      do {
        Mask other=0;
        for (int j=0;j<(int)edges.size();++j) if(graph&(1U<<j)) {
          auto [x,y]=edges[j]; pair<int,int> edge=minmax(perm[x],perm[y]);
          other |= 1U<<distance(edges.begin(),find(edges.begin(),edges.end(),edge));
        }
        seen[other]=true;
      }while(next_permutation(perm.begin(),perm.end()));
      array<Mask,5> adj{};
      for(int j=0;j<(int)edges.size();++j) if(graph&(1U<<j)) {
        auto [x,y]=edges[j];adj[x]|=1U<<y;adj[y]|=1U<<x;
      }
      array<int,5> privateTriangles{};
      int internal=0;
      for(int x=0;x<p;++x)for(int y=x+1;y<p;++y)for(int z=y+1;z<p;++z)
        if((adj[x]>>y&1U) && (adj[x]>>z&1U) && (adj[y]>>z&1U)){
          ++privateTriangles[x];++privateTriangles[y];++privateTriangles[z];++internal;
        }
      for(auto a:aRows)for(auto b:aRows)if(b>=a)for(auto c:aRows)if(c>=b)
        for(auto d:bRows)for(auto e:bRows)if(e>=d) {
          array<int,5> tri=privateTriangles;
          int sum=6+internal, dExtra=0, eExtra=0;
          bool okay=true;
          for(auto m:{a,b,c}) {
            int dx=popcount(m&d), ex=popcount(m&e), rim=0;
            for(int x=0;x<p;++x) if((m>>x)&1U) {
              int degree=popcount(m&adj[x]);rim+=degree;
              tri[x]+=degree+int((d>>x)&1)+int((e>>x)&1);
            }
            rim/=2;
            if(2+dx+ex+rim>5)okay=false;
            dExtra+=dx;eExtra+=ex;sum+=dx+ex+rim;
          }
          if(!okay||dExtra>2||eExtra>2||sum<=best)continue;
          for (int x=0;x<p;++x) {
            int degree=popcount(adj[x]);
            for (auto m:{a,b,c,d,e}) degree+=(m>>x)&1;
            if(degree>5||tri[x]>5)okay=false;
          }
          if(okay){best=sum;witness={graph,a,b,c,d,e};}
        }
    }
    auto [g,a,b,c,d,e]=witness;
    cout<<p<<"  "<<classes<<"  "<<best<<"  "<<5*(6+p)-3*best<<"  "<<g<<' '<<a<<' '<<b<<' '<<c<<' '<<d<<' '<<e<<'\n';
  }
}
