// Independent matching-first side optimizer. No producer code is imported.
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
int ebit[6][6], endpoints[15], touch[64], vc[32768], cq[32768];
vector<int> triangles;
int bits(int x){return __builtin_popcount((unsigned)x);}
void matching(int graph,int available,int selected,vector<int>&out){
  if(!available){out.push_back(selected);return;}
  int v=__builtin_ctz((unsigned)available),rest=available^(1<<v);
  matching(graph,rest,selected,out);
  for(int u=v+1;u<6;u++)if((rest>>u&1)&&(graph&ebit[v][u]))
    matching(graph,rest^(1<<u),selected|ebit[v][u],out);
}
void packing(int graph,int pos,int chosen,set<int>&out){
  out.insert(chosen);
  for(int j=pos;j<(int)triangles.size();j++)if((graph&triangles[j])==triangles[j])
    packing(graph^triangles[j],j+1,chosen|triangles[j],out);
}
struct Witness{int value=99,a=0,m=0,q=0;};
int main(){
  int j=0;
  for(int a=0;a<6;a++)for(int b=a+1;b<6;b++,j++)
    ebit[a][b]=ebit[b][a]=1<<j,endpoints[j]=(1<<a)|(1<<b);
  for(int q=0;q<64;q++)for(int e=0;e<15;e++)if(endpoints[e]&q)touch[q]|=1<<e;
  for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)for(int c=b+1;c<6;c++)
    triangles.push_back(ebit[a][b]|ebit[a][c]|ebit[b][c]);
  for(int graph=1;graph<32768;graph++){
    int e=__builtin_ctz((unsigned)graph),a=__builtin_ctz((unsigned)endpoints[e]);
    int b=__builtin_ctz((unsigned)(endpoints[e]^(1<<a)));
    int ga=graph&~touch[1<<a],gb=graph&~touch[1<<b];
    if(vc[ga]<=vc[gb])vc[graph]=1+vc[ga],cq[graph]=cq[ga]|1<<a;
    else vc[graph]=1+vc[gb],cq[graph]=cq[gb]|1<<b;
  }
  int graph,k;
  while(cin>>graph>>k){
    int size=1<<k;vector<Witness> table(size*size);vector<int> matchings;
    matching(graph,63,0,matchings);
    for(int m:matchings){
      int occupied=0;for(int e=0;e<15;e++)if(m>>e&1)occupied|=endpoints[e];
      set<int> packed;packing(graph^m,0,0,packed);
      for(int a:packed){
        int remaining=graph^m^a;
        for(int req=0;req<size;req++){
          int residual=remaining&~touch[req],q=req|cq[residual];
          int value=bits(a)/3-bits(m)+bits(q);
          auto& w=table[(occupied&(size-1))*size+req];
          if(value<w.value)w={value,a,m,q};
        }
      }
    }
    for(int bit=1;bit<size;bit*=2)for(int free=0;free<size;free++)if(free&bit)
      for(int req=0;req<size;req++){
        auto& w=table[free*size+req];auto low=table[(free^bit)*size+req];
        if(low.value<w.value)w=low;
      }
    cout<<graph<<' '<<k;
    for(auto w:table)cout<<' '<<w.value<<' '<<w.a<<' '<<w.m<<' '<<w.q;
    cout<<'\n';
  }
}
