// Independent directed-wedge triangle consistency. Low-codegree maps are
// supplied unrestricted; degree-four maps have checked positive exclusions.
#include <array>
#include <bitset>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
struct Root{int type,degree;std::array<int,4>wedge;};
struct Glue{int a,b;std::array<int,4>p;};
using Set=std::bitset<4096>;
int main(int argc,char**argv){
 if(argc!=4)return 2;std::ifstream in(argv[1]);int nt,nr,nw;in>>nt>>nr>>nw;if(nw>4096)return 3;
 std::vector<std::string>names(nt);for(auto&s:names)in>>s;
 std::vector<Root>roots(nr);for(auto&r:roots){in>>r.type>>r.degree;for(int j=0;j<r.degree;j++)in>>r.wedge[j];}
 std::vector<int>reverse(nw);for(int&v:reverse)in>>v;
 for(int i=0;i<nw;i++)if(reverse[reverse[i]]!=i)return 4;
 std::vector<Glue>live;while(true){Glue g;if(!(in>>g.a>>g.b))break;for(int j=0;j<roots[g.a].degree;j++)in>>g.p[j];live.push_back(g);}
 std::vector<bool>active(nt,true);std::vector<std::array<int,3>>rounds;
 while(true){
  std::vector<Set>partners(nw),reversed_partners(nw);std::vector<bool>has_glue(nr);
  for(const auto&g:live){has_glue[g.a]=has_glue[g.b]=true;
   for(int j=0;j<roots[g.a].degree;j++){
    int a=roots[g.a].wedge[j],b=roots[g.b].wedge[g.p[j]];
    partners[a].set(b);partners[b].set(a);reversed_partners[a].set(reverse[b]);reversed_partners[b].set(reverse[a]);
   }
  }
  for(int i=0;i<nr;i++)if(!has_glue[i])active[roots[i].type]=false;
  std::vector<unsigned char>cache(nw*nw,0);std::vector<Glue>next;next.reserve(live.size());
  for(const auto&g:live){
   if(!active[roots[g.a].type]||!active[roots[g.b].type])continue;bool consistent=true;
   for(int j=0;j<roots[g.a].degree;j++){
    int a=roots[g.a].wedge[j],b=roots[g.b].wedge[g.p[j]],key=a*nw+b;
    if(!cache[key]){
     // A third center must provide some wedge z related to reverse(a),
     // whose reverse is related to reverse(b).
     bool exists=(partners[reverse[a]]&reversed_partners[reverse[b]]).any();
     cache[key]=cache[b*nw+a]=exists?1:2;
    }
    if(cache[key]==2){consistent=false;break;}
   }
   if(consistent)next.push_back(g);
  }
  int alive=0;for(bool v:active)alive+=v;rounds.push_back({(int)live.size(),(int)next.size(),alive});
  bool stable=next.size()==live.size();live.swap(next);if(stable)break;
 }
 std::ofstream types(argv[2]),glues(argv[3]);for(int i=0;i<nt;i++)if(active[i])types<<names[i]<<'\n';
 for(const auto&g:live){glues<<g.a<<' '<<g.b;for(int j=0;j<roots[g.a].degree;j++)glues<<' '<<g.p[j];glues<<'\n';}
 std::cout<<"{\"initial_types\":"<<nt<<",\"roots\":"<<nr<<",\"ordered_wedges\":"<<nw<<",\"rounds\":[";
 for(int i=0;i<(int)rounds.size();i++){if(i)std::cout<<',';auto[a,b,c]=rounds[i];std::cout<<'['<<a<<','<<b<<','<<c<<']';}
 std::cout<<"]}\n";
}
