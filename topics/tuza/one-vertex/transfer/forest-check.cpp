// Enumerate labelled old graphs with head set the first u vertices.
// For every family of owners indexed by all bases, check maximal size exactly.
// Reconstruct the forest cover by dynamic programming then scan original triangles.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;
using Mask=uint32_t;
constexpr int P=32;
Mask e[8][8], head, ext, F;
int n,u,q;
vector<Mask>tri,base,contacts,owners;
vector<Mask> choices[P];
Mask labels, nb[P], viable[P], reached;
long long families, eligible, nonempty, deficit, multiple, alt, three, freelegs;
int deepest, impossible, mx;
int bit(Mask m){return __builtin_ctz(m);}
int cnt(Mask m){return __builtin_popcount(m);}
#define EACH(i,m) for(Mask _##i=m,i; _##i && ((i=_##i & -_##i),true); _##i-=i)
bool larger(int i, int k, Mask used){
    if(!k) return true;
    for(;i+k<=int(tri.size());++i)
        if(!(used&tri[i])&&larger(i+1,k-1,used|tri[i])) return true;
    return false;
}
void root(int v,int p,int depth){
    assert(!(reached&(1u<<v)));
    reached |= 1u<<v;
    viable[v]=(1u<<choices[v].size())-1;
    EACH(t,nb[v]) if(bit(t)!=p){
        int w=bit(t); root(w,v,depth+1);
        for(int i=0;i<int(choices[v].size());++i){
            bool ok=false;
            EACH(j,viable[w]) if(!(choices[v][i]&choices[w][bit(j)]))ok=true;
            if(!ok) viable[v]&=~(1u<<i);
        }
    }
    if(!viable[v]&&depth>deepest){deepest=depth; impossible=v;}
}
Mask paid, visited;
void block(int v,int p){
    assert(!(visited&(1u<<v))); visited|=1u<<v;
    for(int i=0;i<int(choices[v].size());++i)if(!(viable[v]&(1u<<i))){
        bool exists=false;
        EACH(t,nb[v])if(bit(t)!=p){
            int w=bit(t);
            if(cnt(viable[w])!=1)continue;
            Mask z=choices[v][i]&choices[w][bit(viable[w])];
            if(!z)continue;
            assert(cnt(z)==1&&!(z&(head|ext)));
            paid|=z; block(w,v);exists=true;break;
        }
        assert(exists);
    }
}
void check(Mask support){
    if(larger(0,q+1,0))return;
    ++families;
    labels=0;
    Mask seen[P]={}, at[P]={};
    for(auto a:contacts){
        assert(a&support);
        labels|=a&ext;
        EACH(t,a&~ext)at[bit(t)]|=a&ext;
        for(int i=0;i<q;i++)if(a&owners[i])seen[i]|=a&ext;
    }
    for(int i=0;i<q;i++) if(cnt(seen[i])>2)return;
    EACH(t,F&~support&~ext)if(cnt(at[bit(t)])>1)return;
    ++eligible;
    if(labels)++nonempty;
    if(any_of(contacts.begin(),contacts.end(),[&](Mask a){return (a&~ext&~support)!=0;}))++freelegs;
    if(any_of(tri.begin(),tri.end(),[&](Mask a){return cnt(a&head)==1&&find(owners.begin(),owners.end(),a)==owners.end();}))++alt;
    if(any_of(tri.begin(),tri.end(),[&](Mask a){return !(a&~head);}))++three;
    EACH(t,labels){choices[bit(t)].clear();nb[bit(t)]=0;}
    for(auto a:contacts) choices[bit(a&ext)].push_back(a);
    for(int i=0;i<q;i++) EACH(t,seen[i]) nb[bit(t)] |=seen[i]&~t;
    Mask C=F&head;
    for(Mask rem=labels;rem;){
        Mask part=rem&-rem,prev=0;
        while(prev!=part){
            prev=part; EACH(t,prev) part|=nb[bit(t)];
        }
        rem &= ~part;
        int s=0;
        for(int i=0;i<q;i++)s+=(seen[i]&part)!=0;
        assert(cnt(part)<=s+1);
        if(cnt(part)<=s){C|=part;continue;}
        ++deficit;
        if(cnt(part)>2)++multiple;
        mx=max(mx,cnt(part));
        reached=0; deepest=-1;
        root(bit(part),-1,0);
        assert(reached==part&&deepest>=0);
        paid=visited=0; block(impossible,-1);
        assert(cnt(paid)==cnt(visited)-1);
        C|=paid|(part&~visited);
    }
    assert(cnt(C)<=2*q);
    for(Mask T:tri)assert(C&T);
    assert(!(F&head&~C)); // equivalent to testing each x-triangle
}
void assignOwners(int i,Mask support){
    if(i==q){check(support);return;}
    for(auto T:tri)if((T&head)==base[i]&&!(T&support)){
        owners.push_back(T);
        assignOwners(i+1,support|T);owners.pop_back();
    }
}
int main(){
  cout<<"n maximum-families theorem-families contacts free-leg alternate head-triangle deficit-parts deficit-size>=3 max-deficit-size\n";
  for(n=1;n<=7;n++){
    int b=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)e[i][j]=1u<<b++;
    families=eligible=nonempty=deficit=multiple=freelegs=alt=three=mx=0;
    for(u=0;u<=n;u++){
      head=ext=0;
      for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
        if(j<u) head|=e[i][j];
        if(i>=u)ext|=e[i][j];
      }
      for(F=0;F<(1u<<b);F++){
        q=cnt(head&F);
        if(cnt(F&~(head|ext))<2*q)continue;
        Mask bases=0; tri.clear();contacts.clear();
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(F&e[i][j])
          for(int k=j+1;k<n;k++){
            Mask T=e[i][j]|e[i][k]|e[j][k];
            if(T&~F)continue;
            tri.push_back(T);
            if(j<u&&k>=u)bases|=T&head;
            if(i<u&&j>=u)contacts.push_back(T);
          }
        if(bases!=(head&F))continue;
        base.clear();EACH(t,bases)base.push_back(t);
        assignOwners(0,0);
      }
    }
    cout<<n<<' '<<families<<' '<<eligible<<' '<<nonempty<<' '<<freelegs<<' '<<alt<<' '<<three<<' '<<deficit<<' '<<multiple<<' '<<mx<<'\n';
  }
}
