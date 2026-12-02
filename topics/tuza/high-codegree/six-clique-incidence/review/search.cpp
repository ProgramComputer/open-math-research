// Independently replay the specified incidence-only construction.
// Enumerate initial packings first, then all affordable clique covers.
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <utility>
#include <vector>
using Mask=unsigned;
int pop(Mask a){return __builtin_popcount(a);}
struct Trial {Mask packed,picked,safe;int budget;};
int main(){
 std::pair<int,int> edge[15];int index[6][6],pos=0;
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++){edge[pos]={a,b};index[a][b]=index[b][a]=pos++;}
 Mask induced[64]{},touch[64]{};
 for(Mask v=0;v<64;v++)for(int e=0;e<15;e++) {
  auto[a,b]=edge[e];Mask ends=(1u<<a)|(1u<<b);
  if((v&ends)==ends)induced[v]|=1u<<e;
  if(v&ends)touch[v]|=1u<<e;
 }
 std::vector<Mask> triangles;
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)for(int c=b+1;c<6;c++)
  triangles.push_back((1u<<index[a][b])|(1u<<index[a][c])|(1u<<index[b][c]));
 std::set<Mask> packed{0};
 for(Mask t:triangles){auto old=packed;for(Mask p:old)if(!(p&t))packed.insert(p|t);}
 std::vector<Mask> covers;
 for(Mask v=0;v<64;v++)covers.push_back(v);
 std::sort(covers.begin(),covers.end(),[](Mask a,Mask b){return std::make_pair(pop(a),a)<std::make_pair(pop(b),b);});
 int minimum_cover[32768]{};Mask unsafe[32768]{};
 for(Mask e=0;e<32768;e++) {
  for(Mask v:covers)if(!(e&~touch[v])){minimum_cover[e]=pop(v);break;}
  for(Mask t:triangles)if(!(e&t))unsafe[e]|=t;
 }
 std::vector<std::pair<Mask,Mask>> matching;
 auto enumerate=[&](auto&&self,Mask available,Mask edges,Mask vertices)->void {
  if(!available){matching.emplace_back(edges,vertices);return;}
  Mask bit=available&-available;int a=__builtin_ctz(bit);Mask rest=available^bit;
  self(self,rest,edges,vertices);
  for(int b=a+1;b<6;b++)if(rest>>b&1)self(self,rest^(1u<<b),edges|(1u<<index[a][b]),vertices|bit|(1u<<b));
 };
 enumerate(enumerate,63,0,0);
 std::vector<Trial> trials;
 for(Mask p:packed)if(p)for(Mask x=0;x<32768;x++) {
  int budget=2*(pop(p)/3)-pop(x);
  if(budget>=0&&!(p&unsafe[x]))trials.push_back({p,x,32767^unsafe[x],budget});
 }
 std::cerr<<"packings "<<packed.size()<<" trials "<<trials.size()<<'\n';
 // Favor larger initial surplus. This differs from producer search ordering.
 std::stable_sort(trials.begin(),trials.end(),[](const Trial&a,const Trial&b){return a.budget>b.budget;});
 int n;
 while(std::cin>>n) {
  std::vector<Mask> blocks(n);for(Mask&b:blocks)std::cin>>b;
  bool found=false;
  for(const Trial&t:trials) {
   int sum=0;
   for(Mask b:blocks) {
    Mask required=induced[b]&t.packed&~t.picked;
    if(!required)continue;
    Mask allowed=induced[b]&t.safe&~t.packed;
    int best=minimum_cover[required];
    for(auto[m,vertices]:matching)if(!(m&~allowed))best=std::min(best,minimum_cover[required&~touch[vertices]]);
    sum+=best;if(sum>t.budget)break;
   }
   if(sum<=t.budget){found=true;break;}
  }
  std::cout<<(found?1:0)<<'\n';
 }
}
