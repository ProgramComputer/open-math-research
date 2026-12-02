// Independent matching-regime link census with positively checked removals.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using U=unsigned;using Edge=std::pair<int,int>;
int pc(U m){return __builtin_popcount(m);}int first(U m){return __builtin_ctz(m);}
struct Graph{
 int n;std::vector<U>a;std::vector<Edge>edges;std::array<std::array<int,11>,11>index{};
 explicit Graph(const std::string&s){n=s[0]-63;assert(n>=3&&n<=11&&s.size()==1+(n*(n-1)/2+5)/6);a.resize(n);
  for(auto&r:index)r.fill(-1);int k=0;
  for(int v=1;v<n;v++)for(int u=0;u<v;u++,k++)if((s[1+k/6]-63)>>(5-k%6)&1){a[u]|=1U<<v;a[v]|=1U<<u;}
  for(int u=0;u<n;u++)for(int v=u+1;v<n;v++)if(a[u]>>v&1){index[u][v]=index[v][u]=edges.size();edges.push_back({u,v});}
 }
 bool necessary()const{
  for(int v=0;v<n;v++){
   assert(pc(a[v])>=2&&pc(a[v])<=4);
   if(pc(a[v])==4)for(U m=a[v];m;m&=m-1)if(pc(a[first(m)]&a[v])>1)return false;
  }
  for(auto[u,v]:edges)if(pc(a[u]&a[v])>=3)return false;
  return true;
 }
 bool reducible(int&packed_count)const{
  std::map<U,int>packings{{0,0}};
  for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)for(int z=y+1;z<n;z++)
   if(index[x][y]>=0&&index[x][z]>=0&&index[y][z]>=0){
    U tri=(1U<<index[x][y])|(1U<<index[x][z])|(1U<<index[y][z]);auto old=packings;
    for(auto[used,count]:old)if(!(used&tri))packings[used|tri]=count+1;
   }
  std::vector<std::pair<U,int>>ordered(packings.begin(),packings.end());
  std::sort(ordered.begin(),ordered.end(),[](auto x,auto y){return x.second<y.second;});
  U full=(1U<<n)-1;
  for(auto[removed,count]:ordered){
   if(count>n/2)continue;std::array<U,11>adj{};
   for(int e=0;e<(int)edges.size();e++)if(!(removed>>e&1)){auto[x,y]=edges[e];adj[x]|=1U<<y;adj[y]|=1U<<x;}
   std::array<int,2048>nu{};std::array<U,2048>mm{};
   for(U mask=1;mask<=full;mask++){
    int x=first(mask);U rest=mask^(1U<<x);nu[mask]=nu[rest];mm[mask]=mm[rest];
    for(U nb=adj[x]&rest;nb;nb&=nb-1){int y=first(nb);U rr=rest^(1U<<y);
     if(1+nu[rr]>nu[mask]){nu[mask]=1+nu[rr];mm[mask]=mm[rr]|(1U<<index[x][y]);}
    }
   }
   for(U q=0;q<=full;q++){
    if(pc(q)+count>nu[full])continue;U residual=full^q,occupied=0,forced=0;bool ok=true;
    for(U m=residual;m;m&=m-1){int x=first(m);U nb=adj[x]&residual;if(pc(nb)>1){ok=false;break;}
     if(nb){int y=first(nb);occupied|=(1U<<x)|(1U<<y);forced|=1U<<index[x][y];}
    }
    if(!ok)continue;U matching=forced|mm[full^occupied];
    if(count+pc(q)>pc(matching))continue;
    // Direct positive witness: edge-disjoint R, matching in G-E(R), Q covers
    // all other edges, and |R|+|Q|<=|M|.
    assert(pc(removed)==3*count&&!(removed&matching));U endpoints=0;
    for(int e=0;e<(int)edges.size();e++)if(matching>>e&1){auto[x,y]=edges[e];U ep=(1U<<x)|(1U<<y);assert(!(ep&endpoints));endpoints|=ep;}
    for(int e=0;e<(int)edges.size();e++)if(!((removed|matching)>>e&1)){auto[x,y]=edges[e];assert(q&((1U<<x)|(1U<<y)));}
    packed_count=count;return true;
   }
  }
  return false;
 }
};
int main(int argc,char**argv){
 if(argc!=3)return 2;std::ifstream in(argv[1]);std::ofstream out(argv[2]);std::string s;
 std::array<long,12>raw{},allowed{},ordinary{},augmented{},remain{};
 while(in>>s){Graph g(s);raw[g.n]++;if(!g.necessary())continue;allowed[g.n]++;int count=0;
  if(g.reducible(count)){if(count)augmented[g.n]++;else ordinary[g.n]++;}
  else{remain[g.n]++;out<<s<<'\n';}
 }
 std::cout<<"[";bool comma=false;
 for(int n=3;n<=11;n++){if(comma)std::cout<<',';comma=true;
  std::cout<<"{\"order\":"<<n<<",\"raw\":"<<raw[n]<<",\"necessary\":"<<allowed[n]<<",\"ordinary_removed\":"<<ordinary[n]<<",\"augmented_removed\":"<<augmented[n]<<",\"retained\":"<<remain[n]<<"}";}
 std::cout<<"]\n";
 return 0;
}
