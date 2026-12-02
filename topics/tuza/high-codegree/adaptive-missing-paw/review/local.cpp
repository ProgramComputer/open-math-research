// Independent augmented positive-certificate oracle. Cover-first private search.
// Adapted from our prior independently reviewed three-missing oracle; no producer includes.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <stdexcept>
#include <vector>
using namespace std;
void need(bool b,const char *s){if(!b)throw runtime_error(s);}
int pc(int x){return popcount(unsigned(x));}
array<pair<int,int>,10> edges;
array<int,10> edge_vertices;
array<int,32> touch{};
vector<int> triangles;
array<array<int,1024>,32> memo;
long long checked=0,full_count=0,partial_count=0,multi_parent_checks=0;

// For a fixed cover Q and a residual graph, remove a triangle through the
// first uncovered edge. This constructs a packing, not a fractional bound.
int triangle_cover(int g,int q){
  int &saved=memo[q][g];if(saved>=0)return saved;
  int uncovered=g&~touch[q];if(!uncovered)return saved=0;
  int first=uncovered&-uncovered,ans=99;
  for(int t:triangles)if((t&first)&&(t&g)==t)
    ans=min(ans,1+triangle_cover(g^t,q));
  return saved=ans;
}
int triangle_witness(int g,int q){
  int used=0;
  while(int uncovered=g&~touch[q]){
    int first=uncovered&-uncovered,chosen=0;
    for(int t:triangles)if((t&first)&&(t&g)==t&&
        triangle_cover(g,q)==1+triangle_cover(g^t,q)){chosen=t;break;}
    need(chosen,"triangle reconstruction");used|=chosen;g^=chosen;
  }
  return used;
}
struct Matching{int e,v,n;};
struct Full{int value=99,q=-1,m=-1;};
struct Oracle{
  int graph;
  array<Full,1024> full;
  array<int,32> matching{},matching_edges{};
  explicit Oracle(int g):graph(g){
    vector<Matching> ms{{0,0,0}};
    for(int e=0;e<10;++e)if(g>>e&1){
      int count=ms.size();
      for(int j=0;j<count;++j)if(!(ms[j].v&edge_vertices[e]))
        ms.push_back({ms[j].e|(1<<e),ms[j].v|edge_vertices[e],ms[j].n+1});
    }
    for(int q=0;q<32;++q)for(auto m:ms){
      int t=triangle_cover(g^m.e,q);if(t==99)continue;
      int value=t+pc(q)-m.n,index=m.v*32+q;
      if(value<full[index].value)full[index]={value,q,m.e};
    }
    // First coordinate may contain unused free spokes; second is a required
    // subset of the actual selected cover. Propagate literal witnesses too.
    for(int bit=1;bit<32;bit*=2)for(int f=0;f<32;++f)for(int r=0;r<32;++r){
      auto &target=full[f*32+r];
      auto improve=[&](int source){if(full[source].value<target.value)target=full[source];};
      if(f&bit)improve((f^bit)*32+r);
      if(!(r&bit))improve(f*32+(r|bit));
    }
    for(int a=0;a<32;++a)for(auto m:ms)if(!(m.v&~a)&&m.n>matching[a]){
      matching[a]=m.n;matching_edges[a]=m.e;
    }
  }
};
struct Term{int free,unselected,weight;};
struct Recipe{int cost=99,mode=0,chosen=0,m=0,q=0,t=0;};

// Completely expand a selected recipe in a small graph: root, all tips,
// and five exterior slots. No numerical dynamic-programming claim is trusted.
void validate(int graph,const vector<int>&parents,Term term,Recipe w,const array<int,4>& pairs){
  int n=parents.size(),order=1+n+5,bit[11][11]{},at=0;
  uint64_t all=0,marked=0,selected=0,spent=0;
  for(int a=0;a<order;++a)for(int b=a+1;b<order;++b)bit[a][b]=at++;
  auto edge=[&](int a,int b){if(a>b)swap(a,b);return uint64_t(1)<<bit[a][b];};
  auto exterior=[&](int p){return 1+n+p;};
  for(int b=0;b<n;++b){
    all|=edge(0,1+b);marked|=edge(0,1+b);
    if(!(term.unselected>>b&1))selected|=edge(0,1+b);
    for(int p=0;p<5;++p)if(parents[b]>>p&1)all|=edge(1+b,exterior(p));
  }
  int active=0;for(int p:parents)active|=p;
  for(int j=0;j<10;++j)if(graph>>j&1)active|=edge_vertices[j];
  need(!(w.q&~active),"selected spoke to a padding position");
  for(int p=0;p<5;++p)if(active>>p&1){
    all|=edge(0,exterior(p));if(w.mode==1)marked|=edge(0,exterior(p));
  }
  for(int j=0;j<10;++j)if(graph>>j&1){auto[a,b]=edges[j];all|=edge(exterior(a),exterior(b));}
  int pack_count=0;
  auto pack=[&](int a,int b,int c){
    uint64_t triangle=edge(a,b)|edge(a,c)|edge(b,c);
    need((triangle&all)==triangle&&!(triangle&spent),"expanded packing collision");
    spent|=triangle;++pack_count;
  };
  auto residual=parents;
  for(int b=0;b<n;++b)if(pairs[b]){
    need(pc(pairs[b])==2 && (pairs[b]&parents[b])==pairs[b],"tip pair in original contacts");
    residual[b]^=pairs[b];
    int a=countr_zero(unsigned(pairs[b]));
    int c=countr_zero(unsigned(pairs[b]^(1<<a)));
    pack(1+b,exterior(a),exterior(c));
    selected|=edge(1+b,exterior(a))|edge(1+b,exterior(c))|edge(exterior(a),exterior(c));
  }
  int code=w.chosen,used_parents=0,required=0,k=0;
  for(int b=0;b<n;++b){
    int digit=code%6;code/=6;

    if(digit){
      int p=digit-1;
      need((term.free>>b&1)&&(residual[b]>>p&1)&&!(used_parents>>p&1),"contact matching");
      used_parents|=1<<p;++k;pack(0,1+b,exterior(p));selected|=edge(1+b,exterior(p));
    }
    if(term.unselected>>b&1)for(int p=0;p<5;++p)
      if((residual[b]>>p&1)&&digit!=p+1)required|=1<<p;
    if(pc(parents[b])>1)++multi_parent_checks;
  }
  need(!code,"contact code overflow");
  int mvertices=0;
  for(int j=0;j<10;++j)if(w.m>>j&1){
    need((graph>>j&1)&&!(mvertices&edge_vertices[j]),"exterior matching");mvertices|=edge_vertices[j];
    auto[a,b]=edges[j];pack(0,exterior(a),exterior(b));selected|=edge(exterior(a),exterior(b));
  }
  need(!(mvertices&used_parents),"used parent matching collision");
  if(w.mode==1){
    need((w.q&required)==required,"missing full required parent");
    int remaining=w.t,nt=0;
    // The recovery packing has at most two triangles on five vertices.
    while(remaining){
      int first=remaining&-remaining,chosen=0;
      for(int t:triangles)if((t&first)&&(t&remaining)==t){chosen=t;break;}
      need(chosen,"triangle union not decomposable");
      int vertices=0;for(int j=0;j<10;++j)if(chosen>>j&1)vertices|=edge_vertices[j];
      need(pc(vertices)==3,"bad exterior triangle");
      int a=countr_zero(unsigned(vertices));vertices^=1<<a;
      int b=countr_zero(unsigned(vertices));vertices^=1<<b;
      int c=countr_zero(unsigned(vertices));
      pack(exterior(a),exterior(b),exterior(c));
      for(int j=0;j<10;++j)if(chosen>>j&1){auto[x,y]=edges[j];selected|=edge(exterior(x),exterior(y));}
      remaining^=chosen;++nt;
    }
    need(!(w.t&w.m),"exterior triangle and matching overlap");
    ++full_count;
  }else{
    need(w.mode==2&&!w.t&&w.q==(used_parents|required),"partial selected spokes");
    need(!(mvertices&~(required&~used_parents)),"partial matching outside required parents");
    ++partial_count;
  }
  for(int p=0;p<5;++p)if(w.q>>p&1)selected|=edge(0,exterior(p));
  need(!(selected&~all)&&!(spent&~(marked|selected)),"unselected spent unmarked edge");
  for(int a=1;a<order;++a)for(int b=a+1;b<order;++b){
    uint64_t triangle=edge(0,a)|edge(0,b)|edge(a,b);
    if((triangle&all)==triangle&&(triangle&marked))need(triangle&selected,"uncovered marked triangle");
  }
  int baseline=n-pc(term.unselected);
  need(pc(uint32_t(selected))+pc(uint32_t(selected>>32))-baseline-2*pack_count==w.cost,
       "literal local cost mismatch");
  ++checked;
}

Recipe price(Oracle&o,const vector<int>&parents,Term term){
  int n=parents.size();vector<int> chosen(n);Recipe best;
  auto visit=[&](auto&&self,int b,int used,int code,int place)->void{
    if(b<n){
      chosen[b]=0;self(self,b+1,used,code,place*6);
      if(term.free>>b&1)for(int p=0;p<5;++p)if((parents[b]>>p&1)&&!(used>>p&1)){
        chosen[b]=1<<p;self(self,b+1,used|(1<<p),code+(p+1)*place,place*6);
      }
      chosen[b]=0;return;
    }
    int required=0;
    for(int i=0;i<n;++i)if(term.unselected>>i&1)required|=parents[i]&~chosen[i];
    auto full=o.full[(31^used)*32+required];
    int full_value=full.value-pc(used);
    if(full_value<best.cost){
      best={full_value,1,code,full.m,full.q,triangle_witness(o.graph^full.m,full.q)};
    }
    int allowed=required&~used,partial=pc(used|required)-o.matching[allowed]-pc(used);
    if(partial<best.cost)best={partial,2,code,o.matching_edges[allowed],used|required,0};
  };
  visit(visit,0,0,0,1);need(best.cost<99,"missing finite recipe");
  return best;
}

int main(int argc,char**argv){
  bool generate=argc==2&&(string(argv[1])=="--generate"||string(argv[1])=="--generate-old");
  bool allow_special=argc==1||string(argv[1])!="--generate-old";
  need(argc==1||generate,"usage: local [--generate|--generate-old]");
  int bit[5][5]{},index=0;
  for(int a=0;a<5;++a)for(int b=a+1;b<5;++b){
    edges[index]={a,b};edge_vertices[index]=(1<<a)|(1<<b);bit[a][b]=1<<index++;
  }
  for(int q=0;q<32;++q)for(int j=0;j<10;++j)if(q&edge_vertices[j])touch[q]|=1<<j;
  for(int a=0;a<5;++a)for(int b=a+1;b<5;++b)for(int c=b+1;c<5;++c)
    triangles.push_back(bit[a][b]|bit[a][c]|bit[b][c]);
  for(auto&row:memo)row.fill(-1);
  map<int,Oracle> oracles;
  struct Option{array<int,4> pairs{};int charge,rest;vector<int>parents;};
  string line;long sites=0,skipped=0,improved=0,special_winners=0;
  while(getline(cin,line)){
    istringstream input(line);int graph,removed;
    if(!(input>>graph))continue;
    vector<int>parents(4);for(int&p:parents)need(bool(input>>p)&&0<=p&&p<32&&pc(p)<=3,"parent set");
    need(0<=graph&&graph<1024,"private graph range");
    if(generate)removed=0;else need(bool(input>>removed),"missing removal flag");
    if(removed){++skipped;continue;}
    for(int p=0;p<5;++p){
      int degree=0;
      for(int j=0;j<10;++j)if((graph>>j&1)&&(edge_vertices[j]>>p&1))++degree;
      for(int mask:parents)if(mask>>p&1)++degree;
      need(degree==0||(2<=degree&&degree<=5),"exterior spoke codegree");
    }
    array<int,256> expected{},answers{};
    if(!generate)for(int&v:expected)need(bool(input>>v),"missing producer bound");
    vector<Option> options;
    // Each paw tip has at most three parents, hence at most one
    // disjoint private base can be spent there. Keep every other contact.
    vector<Option> frontier{{{},0,graph,parents}};
    for(int b=0;b<4;++b){
      auto next=frontier;
      if(allow_special)for(const auto &o:frontier)for(int j=0;j<10;++j){
        int endpoints=edge_vertices[j];
        if(!(o.rest>>j&1)||(endpoints&o.parents[b])!=endpoints)continue;
        Option candidate=o;
        candidate.pairs[b]=endpoints;
        ++candidate.charge;
        candidate.rest^=1<<j;
        candidate.parents[b]^=endpoints;
        next.push_back(candidate);
      }
      frontier.swap(next);
    }
    options.swap(frontier);
    for(const auto&o:options)oracles.try_emplace(o.rest,o.rest);
    for(int f=0;f<16;++f)for(int r=0;r<16;++r){
      Recipe best;array<int,4> pairs{};
      for(auto&option:options){
        auto w=price(oracles.at(option.rest),option.parents,{f,r,1});
        w.cost+=option.charge;
        if(w.cost<best.cost){best=w;pairs=option.pairs;}
      }
      validate(graph,parents,{f,r,1},best,pairs);
      if(any_of(pairs.begin(),pairs.end(),[](int p){return p!=0;}))++special_winners;
      answers[16*f+r]=best.cost;
      if(!generate){
        need(best.cost<=expected[16*f+r],"producer price below independent positive recipe");
        if(best.cost<expected[16*f+r])++improved;
      }
    }
    if(generate){
      cout<<graph;for(int p:parents)cout<<' '<<p;cout<<" 0";
      for(int v:answers)cout<<' '<<v;cout<<'\n';
    }
    ++sites;
  }
  auto &summary=generate?cerr:cout;
  summary<<sites<<' '<<skipped<<' '<<checked<<' '<<full_count<<' '<<partial_count<<' '
      <<special_winners<<' '<<improved<<' '<<multi_parent_checks<<'\n';
}
