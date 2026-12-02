// Independent full 17-edge core enumeration for K7 minus a four-cycle.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
struct State{int mask,count;array<int,3>spokes;};
int main(){
  int e[7][7]{},count=0,rim=0;
  set<pair<int,int>> missing{{3,4},{4,5},{5,6},{3,6}};
  for(int a=0;a<7;++a)for(int b=a+1;b<7;++b)if(!missing.count({a,b})){
    e[a][b]=e[b][a]=1<<count++;if(a>=3)rim|=e[a][b];
  }
  vector<int> triangles;
  for(int a=0;a<7;++a)for(int b=a+1;b<7;++b)for(int c=b+1;c<7;++c)
    if(e[a][b]&&e[a][c]&&e[b][c])triangles.push_back(e[a][b]|e[a][c]|e[b][c]);
  // Enumerate triangle subsets recursively, then quotient duplicate spent
  // edge sets. The search itself does not import any producer core rows.
  set<int> packing_masks;
  auto enumerate=[&](auto&&self,int at,int used)->void{
    if(at==int(triangles.size())){packing_masks.insert(used);return;}
    self(self,at+1,used);
    if(!(used&triangles[at]))self(self,at+1,used|triangles[at]);
  };
  enumerate(enumerate,0,0);
  auto state=[&](int m){State out{m,popcount(unsigned(m)),{}};
    for(int i=0;i<3;++i)for(int b=0;b<4;++b)if(m&e[i][3+b])out.spokes[i]|=1<<b;
    return out;
  };
  vector<State> packs,covers;
  for(int z:packing_masks)packs.push_back(state(z));
  for(int x=0;x<(1<<count);++x)
    if(all_of(triangles.begin(),triangles.end(),[&](int t){return bool(x&t);}))covers.push_back(state(x));
  array<array<int,256>,8> profiles;
  for(auto&row:profiles)for(int&v:row)cin>>v;
  array<int,64> best,best_x,best_z;best.fill(99);
  long trials=0;
  int uniform=999;
  map<array<int,3>,int> role_minimum;
  for(auto z:packs)for(auto x:covers){
    if(z.mask&rim&~x.mask)continue;
    ++trials;int base=x.count-2*z.count/3;array<int,3>keys{};
    for(int i=0;i<3;++i)keys[i]=16*(15^z.spokes[i])+(15^x.spokes[i]);
    int averaged=8*base;
    for(int h=0;h<8;++h)for(int i=0;i<3;++i)averaged+=profiles[h][keys[i]];
    uniform=min(uniform,averaged);
    auto [it,added]=role_minimum.try_emplace(keys,base);if(!added)it->second=min(it->second,base);
    for(int h=0;h<8;++h)for(int k=0;k<8;++k){
      int cost=base+profiles[0][keys[0]]+profiles[h][keys[1]]+profiles[k][keys[2]],id=8*h+k;
      if(cost<best[id]){best[id]=cost;best_x[id]=x.mask;best_z[id]=z.mask;}
    }
  }
  cout<<packs.size()<<' '<<covers.size()<<' '<<trials<<' '<<role_minimum.size()<<' '<<uniform<<'\n';
  for(int i=0;i<64;++i)cout<<i/8<<' '<<i%8<<' '<<best[i]<<' '<<best_x[i]<<' '<<best_z[i]<<'\n';
}
