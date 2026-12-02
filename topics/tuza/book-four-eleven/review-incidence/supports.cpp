// Independent pair incidence: no submitted support or removal files consumed.
#include <algorithm>
#include <array>
#include <bitset>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using Profile=std::array<int,256>;
struct Root{std::string g;int r,type;Profile p;};
int main(int argc,char**argv){
 if(argc!=6)return 2;int shape=std::stoi(argv[1]);std::ifstream input(argv[2]),core_in(argv[3]);std::ofstream failures(argv[4]),supports(argv[5]);
 std::vector<Root>roots;std::vector<std::string>types;std::map<std::string,int>type_id;
 while(true){Root row;if(!(input>>row.g>>row.r))break;for(int&v:row.p)input>>v;
  if(!type_id.count(row.g)){type_id[row.g]=types.size();types.push_back(row.g);}row.type=type_id.at(row.g);roots.push_back(row);
 }
 if(types.size()>2048)return 3;
 std::vector<std::array<int,3>>core;std::array<int,3>c;while(core_in>>c[0]>>c[1]>>c[2])core.push_back(c);
 std::sort(core.begin(),core.end(),[](auto a,auto b){return a[2]<b[2];});
 std::vector<std::array<int,4>>perms;std::array<int,4>p={0,1,2,3};
 do{std::vector<std::pair<int,int>>image;
  std::vector<std::pair<int,int>>rim=shape==2?std::vector<std::pair<int,int>>{{0,1},{2,3}}:std::vector<std::pair<int,int>>{{0,1}};
  for(auto[a,b]:rim)image.push_back(std::minmax(p[a],p[b]));std::sort(image.begin(),image.end());if(image==rim)perms.push_back(p);
 }while(std::next_permutation(p.begin(),p.end()));
 std::vector<std::vector<Profile>>oriented(roots.size(),std::vector<Profile>(perms.size()));
 for(int j=0;j<(int)roots.size();j++)for(int k=0;k<(int)perms.size();k++)for(int state=0;state<256;state++){
  int s=0,q=0;for(int a=0;a<4;a++){if(state>>(4+a)&1)s|=1<<perms[k][a];if(state>>a&1)q|=1<<perms[k][a];}
  oriented[j][k][state]=roots[j].p[16*s+q];
 }
 std::vector<std::bitset<2048>>support(roots.size());long long tests=0,failed=0,failed_pairs=0,comparisons=0;
 for(int i=0;i<(int)roots.size();i++)for(int j=i;j<(int)roots.size();j++){
  bool any=false;
  for(int k=0;k<(int)perms.size();k++){
   tests++;bool success=false;
   for(auto[a,b,cost]:core){comparisons++;if(cost+roots[i].p[a]+oriented[j][k][b]<=0){success=true;break;}}
   if(success)continue;failed++;any=true;support[i].set(roots[j].type);support[j].set(roots[i].type);
   failures<<i<<' '<<j<<' ';for(int a:perms[k])failures<<a;failures<<'\n';
  }
  failed_pairs+=any;
 }
 for(int i=0;i<(int)roots.size();i++){
  supports<<i<<' '<<support[i].count();for(int j=0;j<(int)types.size();j++)if(support[i][j])supports<<' '<<j;supports<<'\n';
 }
 std::cout<<"{\"types\":"<<types.size()<<",\"roots\":"<<roots.size()<<",\"automorphisms\":"<<perms.size()<<",\"core_states\":"<<core.size()
          <<",\"bijections\":"<<tests<<",\"uncovered_bijections\":"<<failed<<",\"supported_unordered_root_pairs\":"<<failed_pairs<<",\"comparisons\":"<<comparisons<<"}\n";
}
