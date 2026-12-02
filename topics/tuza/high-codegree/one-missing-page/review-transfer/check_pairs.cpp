// Independent canonical-pair coverage. No antichain/pruning input is used.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Profile=array<int,256>;
struct Row{int graph;Profile price;};
struct Used{long count=0;int a,b;array<int,4> p;int i,j;};
int main(){
  ifstream in("profile-values.txt"),templates("templates.txt");vector<Row> rows;
  int graph,k;
  while(in>>graph>>k){
    vector<int> vals(1<<(2*k));for(int&v:vals)in>>v;
    if(k!=4)continue;
    int degrees[6]={},e=0;
    for(int a=0;a<6;a++)for(int b=a+1;b<6;b++,e++)if(graph>>e&1)degrees[a]++,degrees[b]++;
    if(*max_element(degrees,degrees+4)>4)continue;
    Row r;r.graph=graph;copy(vals.begin(),vals.end(),r.price.begin());rows.push_back(r);
  }
  array<array<int,256>,256> core{};
  for(int i=0;i<256;i++)for(int j=0;j<256;j++){
    int cost,free,ori;templates>>cost>>free>>ori;core[i][j]=cost==150?1000:cost;
  }
  vector<array<int,4>> permutations;array<int,4>p{0,1,2,3};
  do{permutations.push_back(p);}while(next_permutation(p.begin(),p.end()));
  vector<array<int,256>> remaps;
  for(auto perm:permutations){
    int remap[16]={};for(int x=1;x<16;x++)remap[x]=remap[x&(x-1)]|1<<perm[__builtin_ctz((unsigned)x)];
    array<int,256> r;for(int x=0;x<256;x++)r[x]=16*remap[x/16]+remap[x%16];remaps.push_back(r);
  }
  long tested=0,failures=0;map<int,Used>used;int highest=-1000;
  for(int a=0;a<(int)rows.size();a++){
    Profile best,argument;best.fill(1000);
    for(int j=0;j<256;j++)for(int i=0;i<256;i++)if(rows[a].price[i]+core[i][j]<best[j]){
      best[j]=rows[a].price[i]+core[i][j];argument[j]=i;
    }
    for(int b=a;b<(int)rows.size();b++)for(int perm=0;perm<24;perm++){
      int value=1000,chosen=-1;
      for(int j=0;j<256;j++){
        int q=best[j]+rows[b].price[remaps[perm][j]];
        if(q<value)value=q,chosen=j;
        if(q<=0)break;
      }
      tested++;highest=max(highest,value);
      if(value>0){failures++;cout<<rows[a].graph<<' '<<rows[b].graph<<' ';for(int x:permutations[perm])cout<<x;cout<<' '<<value<<'\n';}
      else{
        int i=argument[chosen],state=256*i+chosen;auto&u=used[state];
        if(!u.count)u.a=rows[a].graph,u.b=rows[b].graph,u.p=permutations[perm],u.i=i,u.j=chosen;
        u.count++;
      }
    }
  }
  ofstream witnesses("pair-plans.txt");
  for(auto[state,u]:used){
    witnesses<<state<<' '<<u.count<<' '<<u.a<<' '<<u.b<<' ';for(int x:u.p)witnesses<<x;
    witnesses<<' '<<u.i<<' '<<u.j<<'\n';
  }
  ofstream report("pair-check.json");
  report<<"{\n  \"status\": \"Independent canonical-pair scan completed\",\n  \"canonical_affected_classes\": "<<rows.size()
        <<",\n  \"second_endpoint_permutations\": 24,\n  \"rooted_cases_tested\": "<<tested
        <<",\n  \"failures\": "<<failures<<",\n  \"highest_accepted_defect\": "<<highest
        <<",\n  \"selected_boundary_plans\": "<<used.size()<<"\n}\n";
  cerr<<"classes "<<rows.size()<<" rooted cases "<<tested<<" failures "<<failures<<" plans "<<used.size()<<'\n';
  return failures?1:0;
}
