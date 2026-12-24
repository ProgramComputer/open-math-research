// Independent constructive checks for the forest and marking proofs.
// Standard graph6, single-character order up to 10. Keep assertions enabled.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using E = uint64_t;  // edge mask
using V = unsigned;  // vertex mask
constexpr int N = 10, B = 1 << N, M = 45;
int pop(E e) {return __builtin_popcountll(e);}
int idx(E e) {assert(e);return __builtin_ctzll(e);}
template<class T> T low(T bits) {return bits & -bits;}
#define EACH(b,s) for(auto b=(s);b;b-=low(b))
E clique[B], star[B], g, blue;
V pairEnd[M];
struct Block {V vertices; E edges;};
vector<Block> ts, qs, packing;
vector<E> covers[B];
bool free4;
struct Counts {
  long long graphs=0, packings=0, forests=0, trees=0, marks=0, exterior=0,
    many=0, requests=0, doubles=0, triples=0, free=0, active=0, paired=0,
    red=0, bluec=0, gains=0, improved=0;
} c;
void init(int n) {
  int k=0;
  for (int j=1;j<n;++j) for(int i=0;i<j;++i) pairEnd[k++]=(1u<<i)|(1u<<j);
  for(V q=0;q<(1u<<n);++q) {
    clique[q]=star[q]=0;
    for(int e=0;e<k;e++) {
      if((q & pairEnd[e])==pairEnd[e]) clique[q]|=E(1)<<e;
      if(q & pairEnd[e]) star[q]|=E(1)<<e;
    }
    covers[q].clear();
    if(pop(q)==4||pop(q)==5)
      for(V r=q;r;r=(r-1)&q) if(pop(r)==2)
        covers[q].push_back(clique[r] | clique[q^r]);
  }
}
// The marking construction treats the blue palette of the full packing.
void marking() {
  ++c.active;
  V head[M]={}, tail[M]={}, tips[M]={};
  E cover=0, marks=0;
  int a=0, r=0;
  for(auto p:packing) {
    E base=0; V pages=0;
    for(auto t:ts) if((t.edges & p.edges) && pop(t.edges & blue)==1) {
      base|=t.edges & blue; pages|=t.vertices & ~p.vertices;
    }
    if(!base) {cover|=p.edges; continue;}
    assert(pop(base)==1);
    ++a;
    if(pop(pages)>1) ++r;
    cover|=base;
    V v=p.vertices ^ pairEnd[idx(base)];
    EACH(b,p.edges^base) {
      int e=idx(b);tail[e]=v;head[e]=pairEnd[e]^v;tips[e]=pages;
    }
  }
  if(a && a==int(packing.size())) ++c.paired;
  for(auto t:ts) if(!(t.edges & cover)) {
    E legs=t.edges & blue;
    assert(pop(legs)>=2);
    int collisions=0;
    EACH(b,legs) EACH(d,b-low(b)) {
      int i=idx(b),j=idx(d);
      if(head[i]!=head[j]) continue;
      ++collisions;
      assert(pop(tips[i])==1 && tips[i]==tips[j]);
      int other=idx(t.edges^low(b)^low(d));
      assert(pairEnd[other]==(tail[i]|tail[j]));
      if(!tail[other]) {marks|=low(b)|low(d);++c.red;}
      else {marks|=(tail[i]==tail[other]?low(b):low(d));++c.bluec;}
    }
    assert(collisions==1);
  }
  for(auto p:packing) assert(pop(p.edges & marks)<=1);
  cover |= marks;
  assert(!(cover & ~blue) && pop(cover)<=int(3*packing.size())-a-r);
  for(auto t:ts) assert(t.edges & cover);
  if(r) ++c.gains;
  if(a<int(packing.size())&&a+r>=int(packing.size())) ++c.improved;
}
// Work only with exceptional owners once all units have been identified.
struct Owner {
  V v;
  E e, base=0;
  V tips=0;
  int mate=-1;
  E incident(V w) const {return e & star[w];}
  E opposite(E edge) const {return clique[(v|tips)^pairEnd[idx(edge)]];}
};
struct Plan { E regular=0, better=0, request=0; };
E cross(const Owner& p, const Owner& q) {
  V common=p.v&q.v;
  return g & star[p.v^common] & star[q.v^common];
}
V support(E edges) {
  V v=0; EACH(b,edges) v|=pairEnd[idx(b)]; return v;
}
bool matching(E edges) {
  EACH(b,edges) if(edges & ~star[pairEnd[idx(b)]]) return true;
  return false;
}
Plan tree(vector<Owner>& os, const vector<int>& part) {
  int root=part.front(), best=0;
  for(int i:part) {
    auto p=os[i];
    int priority=p.mate>=0 ? 0 : !p.base ? 1 : pop(p.base)==1 ? 2 : 3;
    if(priority>best) {best=priority;root=i;}
  }
  array<int,N> pa;pa.fill(-2);pa[root]=-1;
  vector<int> order{root};
  for(unsigned t=0;t<order.size();t++) {
    int i=order[t];
    for(int j:part) if(pa[j]==-2&&(os[i].v&os[j].v)) {
      pa[j]=i;order.push_back(j);
    }
  }
  assert(order.size()==part.size());
  E pay[N]={}, partEdges=0;
  for(int i:part) partEdges |= os[i].e;
  for(int i:order) {
    auto p=os[i];
    if(!p.base) pay[i]=i==root?p.e-low(p.e):p.incident(p.v&os[pa[i]].v);
    else if(pop(p.base)==1) pay[i]=p.base;
    if(p.mate>=0 && pa[p.mate]==i) pay[i]=p.e;
  }
  // Each child handles the edge to its parent. Do not use unit covers here.
  for(int i:order) {
    auto p=os[i]; V centre=0;
    E choices=0;
    if(i!=root) {
      int j=pa[i]; auto q=os[j]; centre=p.v&q.v;
      if(!p.base || p.mate>=0) continue;
      E links=cross(p,q);
      choices=p.incident(centre);
      if(pop(p.base)==1) choices|=q.incident(centre);
      EACH(b,links) {
        E spokes=clique[centre|pairEnd[idx(b)]]^low(b);
        E paid=p.base | (q.base==q.e?0:q.base);
        if(pop(p.base)==3 || !(spokes&paid)) choices &= spokes;
      }
      if(pop(p.base)==1) {
        assert(choices);pay[i]|=low(choices);continue;
      }
    }
    if(pop(p.base)==3) {
      E edge=i==root?low(p.e):low(choices);
      assert(edge);pay[i]=edge|p.opposite(edge);
    }
  }
  Plan plan;
  for(int i:part) {
    plan.regular|=pay[i];
    if(i!=root && os[root].mate!=i) plan.better|=pay[i];
  }
  assert(pop(plan.regular)<=2*int(part.size()));
  auto x=os[root];
  if(best==3) {
    plan.request=low(blue & star[x.tips] & star[x.v]);
    assert(plan.request);
    plan.better|=x.opposite(plan.request);
  } else if(best) {
    plan.better|=low(x.base?x.base:x.e);
  } else {
    auto y=os[x.mate]; V s=x.v|y.v;
    E links=cross(x,y);
    if((x.tips|y.tips)&~s) {
      ++c.exterior;
      assert(pop(links)==2 && (links&blue)==links);
      plan.request=low(links);
      E other=links^plan.request;
      plan.better|=x.base|y.base|clique[(x.v&y.v)|(x.v&pairEnd[idx(other)])];
    } else {
      E target=low(clique[s]&~g);
      if(!target) target=plan.request=low(links&blue);
      assert(target);
      V both=pairEnd[idx(target)];
      V triple=both|low(s^both);
      plan.better|=(clique[triple]|clique[s^triple])&g&~target;
    }
  }
  assert(pop(plan.better)<2*int(part.size()));
  assert(!((plan.regular|plan.better)&~g));
  for(auto t:ts) if(t.edges&partEdges) {
    assert(t.edges&plan.regular);
    assert(t.edges&(plan.better|plan.request));
  }
  if(plan.request) {
    assert((plan.request&blue) && (pairEnd[idx(plan.request)]&support(partEdges)));
    ++c.requests;
  }
  return plan;
}
void forest() {
  vector<Block> units;
  E unitEdges=0;
  for(auto q:qs) {
    E within=0;
    for(auto p:packing) if((p.vertices&q.vertices)==p.vertices) within|=p.edges;
    if((blue&q.edges)==within && pop(within)==3*(pop(q.vertices)-3)) {
      assert(!(within&unitEdges));units.push_back(q);unitEdges|=q.edges;
    }
  }
  E D=blue&~unitEdges;
  vector<Owner> os;
  for(auto p:packing) if(p.edges & D) os.push_back({p.vertices,p.edges});
  // A connected component is a tree iff its degree sum equals twice its order minus two.
  vector<vector<int>> parts;
  int n=int(os.size());
  // Each new owner in a rooted forest contributes at least two fresh vertices.
  // No graph on at most ten vertices can have five exceptional owners in a forest.
  if(n>=5) return;
  bool seen[N]={};
  for(int i=0;i<n;i++) if(!seen[i]) {
    int degree=0;vector<int> part{i};seen[i]=true;
    for(unsigned t=0;t<part.size();t++) for(int j=0;j<n;j++) {
      int a=part[t];
      if(a==j||!(os[a].v&os[j].v)) continue;
      ++degree;
      if(!seen[j]) {part.push_back(j);seen[j]=true;}
    }
    if(degree!=2*(int(part.size())-1)) return;
    parts.push_back(part);
  }
  ++c.forests;
  c.trees+=parts.size();
  if(n>=4) ++c.many;
  for(auto t:ts) {
    E d=t.edges&D;
    if(!d) assert(any_of(units.begin(),units.end(),[&](Block q){return (q.edges&t.edges)==t.edges;}));
    if(pop(d)==1) for(auto& p:os) if(p.e&d) {
      p.base|=d;p.tips|=t.vertices&~p.v;
    }
  }
  for(int i=0;i<n;i++) {
    auto& p=os[i];
    if(pop(p.base)>1) assert(p.base==p.e && pop(p.tips)==1);
    for(int j=0;j<i;j++) {
      auto& q=os[j]; V v=p.v&q.v; if(!v) continue;
      E links=cross(p,q);
      assert(!(links&D));
      if(pop(p.base)==3) assert(pop(support(links)&p.v)<=1);
      if(pop(q.base)==3) assert(pop(support(links)&q.v)<=1);
      if(p.base==(p.e^p.incident(v)) && q.base==(q.e^q.incident(v)) && matching(links)) {
        assert(p.mate<0 && q.mate<0);
        p.mate=j;q.mate=i;++c.marks;
        if((p.tips|q.tips)&~(p.v|q.v)) {
          assert(pop(links)==2 && (links&blue)==links);
          E common[2]={};
          for(auto h:units) if(h.edges&links) {
            assert(pop(h.vertices)==4);
            common[bool(h.edges&low(links))]=h.edges;
          }
          assert(pop(common[0]&common[1])==1);
        }
      }
    }
  }
  vector<Plan> plans;
  for(auto& part:parts) plans.push_back(tree(os,part));
  E cover=0;
  for(auto q:units) {
    int count=0;
    for(auto p:plans) count+=bool(p.request&q.edges);
    if(count>1) ++c.doubles;
    if(count>2) ++c.triples;
    int base=2*(pop(q.vertices)-3), score=-1;
    E pick=0;
    auto consider=[&](E edges) {
      int net=base-pop(edges);
      for(auto p:plans) net+=bool(p.request&edges);
      if(net>score) {pick=edges;score=net;}
    };
    for(E h:covers[q.vertices]) consider(h);
    if(base==2) consider(blue&q.edges);
    assert(2*score>=count);cover|=pick;
  }
  E paid=cover;
  for(auto p:plans) paid|=(!p.request || (p.request&cover))?p.better:p.regular;
  assert(!(paid&~g));
  assert(pop(paid)<=2*int(packing.size())-(int(parts.size())+1)/2);
  for(auto t:ts) assert(t.edges&paid);
}
int maximum;
void search(unsigned first,bool verify) {
  int size=int(packing.size());
  if(verify && size==maximum) {
    assert(pop(blue)==3*maximum);
    ++c.packings;
    if(free4) marking();
    forest();
    return;
  }
  if(!verify) maximum=max(size,maximum);
  for(unsigned j=first;j<ts.size();j++) {
    if(size+int(ts.size()-j)<maximum) break;
    auto t=ts[j];
    if(t.edges&blue) continue;
    packing.push_back(t);blue|=t.edges;
    search(j+1,verify);
    blue^=t.edges;packing.pop_back();
  }
}
void run(int n) {
  ++c.graphs;ts.clear();qs.clear();
  for(V v=0;v<(1u<<n);v++) if((clique[v]&g)==clique[v]) {
    if(pop(v)==3) ts.push_back({v,clique[v]});
    if(pop(v)==4||pop(v)==5) qs.push_back({v,clique[v]});
  }
  free4=qs.empty();if(free4) ++c.free;
  maximum=0;search(0,false);search(0,true);
}
void report() {
  cout<<"graphs "<<c.graphs<<" packings "<<c.packings<<" forest "<<c.forests<<" trees "<<c.trees
      <<" four-owners "<<c.many<<" marked-pairs "<<c.marks<<" exterior-root "<<c.exterior
      <<" requests "<<c.requests<<" multiple "<<c.doubles<<" triple "<<c.triples<<'\n';
  cout<<"K4-free "<<c.free<<" packings "<<c.active<<" fully-active-nonempty "<<c.paired
      <<" red "<<c.red<<" blue "<<c.bluec<<" with-multipage "<<c.gains
      <<" inactive-but-factor-two "<<c.improved<<endl;
}
int main(int argc,char** argv) {
  for(int f=1;f<argc;f++) {
    c={};
    ifstream file(argv[f]);string line;int n=0;
    while(file>>line) {
      assert(line[0]>=63 && line[0]<=63+N);
      if(!n) {n=line[0]-63;init(n);}
      assert(line[0]-63==n && int(line.size())==1+(n*(n-1)/2+5)/6);
      g=0;
      for(int i=0;i<n*(n-1)/2;i++)
        if((line[1+i/6]-63)&(32>>(i%6))) g|=E(1)<<i;
      run(n);
    }
    assert(c.graphs);report();
  }
  // Three K4 petals meet a central K4 at the edges of a triangle.
  c={};init(10);
  g=clique[15] | clique[3+16+32] | clique[6+64+128] | clique[5+256+512];
  run(10);report();assert(c.triples);
}
