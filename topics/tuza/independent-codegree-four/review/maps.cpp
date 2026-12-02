// Independent compatible common-neighbor bijections and partial-spoke tests.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>
struct Root{
 int degree,H;std::array<int,64>cost{},sup{};std::array<int,4>minimum{};
 std::vector<std::pair<int,int>>zero;std::array<bool,256>partner{};
 bool adjacent[4][4]{};
};
bool reduces(const Root&a,const Root&b,const std::vector<int>&p){
 int d=a.degree,full=(1<<d)-1;std::array<int,16>forward{};
 for(int mask=1;mask<=full;++mask){int bit=__builtin_ctz((unsigned)mask);forward[mask]=forward[mask&(mask-1)]|(1<<p[bit]);}
 for(int c=0;c<d;++c){
  if(a.minimum[c]+b.minimum[p[c]]<=1)return true;
  for(int Q=0;Q<=full;++Q)if(a.cost[16*c+Q]+b.sup[16*p[c]+(full^forward[Q])]<=2)return true;
 }
 for(auto[R,Q]:a.zero)if(b.partner[16*forward[R]+forward[Q]])return true;
 return false;
}
int main(){int nr;std::cin>>nr;std::vector<Root>roots(nr);
 for(auto&r:roots){int nz;std::cin>>r.degree>>r.H;assert(r.degree>=2&&r.degree<=4);int bit=0;
  for(int a=0;a<r.degree;++a)for(int b=a+1;b<r.degree;++b,++bit)r.adjacent[a][b]=r.adjacent[b][a]=(r.H>>bit)&1;
  for(int&v:r.cost)std::cin>>v;std::cin>>nz;r.zero.resize(nz);for(auto&[R,Q]:r.zero)std::cin>>R>>Q;
  r.sup=r.cost;int full=(1<<r.degree)-1;
  for(int c=0;c<r.degree;++c){
   for(int b=0;b<r.degree;++b)for(int q=0;q<=full;++q)if(!(q&(1<<b)))r.sup[16*c+q]=std::min(r.sup[16*c+q],r.sup[16*c+(q|(1<<b))]);
   r.minimum[c]=r.sup[16*c];
  }
  for(int R=0;R<=full;++R)for(int Q=0;Q<=full;++Q)
   for(auto[S,T]:r.zero)if(!(R&~T)&&!(S&~Q)){r.partner[16*R+Q]=true;break;}
 }
 std::array<long long,5>candidates{},kept{};
 for(int a=0;a<nr;++a)for(int b=a;b<nr;++b){auto&A=roots[a];auto&B=roots[b];if(A.degree!=B.degree)continue;
  std::vector<int>p(A.degree);std::iota(p.begin(),p.end(),0);
  do{bool compatible=true;
   for(int i=0;i<A.degree;++i)for(int j=i+1;j<A.degree;++j)if(A.adjacent[i][j]!=B.adjacent[p[i]][p[j]])compatible=false;
   if(!compatible)continue;++candidates[A.degree];
   if(A.H==0&&B.H==0&&reduces(A,B,p))continue;
   ++kept[A.degree];std::cout<<"K "<<a<<' '<<b;for(int v:p)std::cout<<' '<<v;std::cout<<'\n';
  }while(std::next_permutation(p.begin(),p.end()));
 }
 for(int d=2;d<=4;++d)std::cout<<"S "<<d<<' '<<candidates[d]<<' '<<kept[d]<<'\n';
}
