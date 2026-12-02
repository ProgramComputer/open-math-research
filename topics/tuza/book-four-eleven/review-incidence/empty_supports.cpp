// Independent empty-root partial pair incidence, retaining every bijection not
// removed by one of the explicitly certified partial-spoke constructions.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <vector>
#include <string>
int pc(unsigned x){return __builtin_popcount(x);}
struct Root{std::string g;int r;std::array<int,64>p;std::vector<std::pair<int,int>>zero;};
struct Right{std::array<int,64>w,upper;std::array<bool,256>compatible{};};
int main(int argc,char**argv){
 if(argc!=3)return 2;std::ifstream in(argv[1]);std::ofstream out(argv[2]);std::vector<Root>roots;
 while(true){Root r;int nz;if(!(in>>r.g>>r.r))break;for(int&v:r.p)in>>v;in>>nz;for(int i=0;i<nz;i++){int a,b;in>>a>>b;r.zero.push_back({a,b});}roots.push_back(r);}
 std::vector<std::array<int,4>>perms;std::array<int,4>perm={0,1,2,3};do{perms.push_back(perm);}while(std::next_permutation(perm.begin(),perm.end()));
 std::vector<std::array<Right,24>>right(roots.size());std::vector<std::array<int,64>>left(roots.size());
 for(int j=0;j<(int)roots.size();j++){
  for(int c=0;c<4;c++)for(int q=0;q<16;q++)left[j][16*c+q]=roots[j].p[16*c+q]+pc(q);
  for(int k=0;k<24;k++){
   auto p=perms[k];std::array<int,16>image{},inverse{};
   for(int q=0;q<16;q++)for(int c=0;c<4;c++){if(q>>c&1)image[q]|=1<<p[c];if(q>>p[c]&1)inverse[q]|=1<<c;}
   auto &target=right[j][k];
   for(int c=0;c<4;c++)for(int q=0;q<16;q++)target.w[16*c+q]=roots[j].p[16*p[c]+image[q]]+pc(q);
   target.upper=target.w;
   for(int c=0;c<4;c++)for(int bit=1;bit<16;bit<<=1)for(int q=0;q<16;q++)if(!(q&bit))target.upper[16*c+q]=std::min(target.upper[16*c+q],target.upper[16*c+(q|bit)]);
   for(auto[a,b]:roots[j].zero){int need=inverse[a],supply=inverse[b];for(int q=0;q<16;q++)if(!(need&~q))for(int r=0;r<16;r++)if(!(r&~supply))target.compatible[16*r+q]=true;}
  }
 }
 long tested=0,retained=0;
 for(int i=0;i<(int)roots.size();i++)for(int j=i;j<(int)roots.size();j++)for(int k=0;k<24;k++){
  tested++;bool certificate=false;auto &r=right[j][k];
  for(int c=0;c<4&&!certificate;c++){
   int best_left=100;for(int q=0;q<16;q++)best_left=std::min(best_left,left[i][16*c+q]);
   if(best_left+r.upper[16*c]<=1){certificate=true;break;}
   for(int q=0;q<16;q++)if(left[i][16*c+q]+r.upper[16*c+(15^q)]<=2){certificate=true;break;}
  }
  if(!certificate)for(auto[a,b]:roots[i].zero)if(r.compatible[16*a+b]){certificate=true;break;}
  if(certificate)continue;retained++;out<<i<<' '<<j<<' ';for(int a:perms[k])out<<a;out<<'\n';
 }
 std::cout<<"{\"roots\":"<<roots.size()<<",\"bijections\":"<<tested<<",\"retained_bijections\":"<<retained<<"}\n";
}
