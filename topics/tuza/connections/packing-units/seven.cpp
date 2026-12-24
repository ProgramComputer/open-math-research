// Independent finite check on 7 labeled vertices. Build with c++ -O3 -std=c++17 seven.cpp -o seven
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
constexpr int n=7, M=n*(n-1)/2, N=1<<M;
int edge[n][n], verts[N], clique[1<<n], tri[35], pack[8], owners, active[60];
unsigned char nu[N],tau[N];
long long cases, singles, singleowners, noowners, shared, pages, multitip, multibase, mixed, common, activecount;
long long independent, twoPaths, allBlocked, needChange, optionalPath;
bool full;
int wt(int g){ return __builtin_popcount(g); }
int bit(int s){return s&-s;}
bool sub(int a,int b){return !(a&~b);}
void test(int G,int A,int k,int nuG){
    ++cases;
    int D=A, units[60], na=0, support=0;
    bool overlap=false;
    for (int i=0;i<owners;i++) {
        int Q=active[i], w=wt(Q)==6?1:2;
        if (wt(Q&A)!=3*w) continue;
        int t=0;
        for(int j=0;j<k;j++) t+=sub(pack[j],Q);
        if(t!=w)continue;
        assert(!(Q&A&support));
        for(int j=0;j<na;j++){
            int S=units[j];
            if(!(Q&S))continue;
            overlap=true;
            assert(wt(Q&S)==1 && !(Q&S&A));
            int U=verts[S]&~verts[Q],V=verts[Q]&~verts[S];
            // Private edge exclusion is asserted for R only. D finalized below.
            assert((U&V)==0);
        }
        units[na++]=Q;
        D &= ~Q;
        support |= Q;
    }
    assert(nuG==k);
    int R=G&~D, r=wt(D)/3;
    if(!r)++noowners;
    if(r==1)++singleowners;
    if(overlap)++shared;
    if(na)++activecount;
    if(!r)full=true;
    if(r<=2)assert(tau[G]<=2*k);
    for(int j=0;j<na;j++)for(int i=0;i<j;i++)if(units[j]&units[i]){
        int U=verts[units[i]]&~verts[units[j]],V=verts[units[j]]&~verts[units[i]];
        assert(!(R&(clique[U|V]&~(clique[U]|clique[V]))));
    }
    int bases[8]={}, tips[8]={};
    for(int t:tri)if(sub(t,G)){
        int B=t&D;
        if(!B){
            int h=0;
            for(int j=0;j<na;j++)h+=sub(t,units[j]);
            assert(h==1);
        } else if(wt(B)==1){
            ++pages;
            for(int j=0;j<k;j++)if(pack[j]&B){
                bases[j]|=B;
                tips[j]|=verts[t]&~verts[pack[j]];
            }
        }
    }
    for(int j=0;j<k;j++)if(pack[j]&D){
        ++singles;
        if(!bases[j])continue;
        if(wt(tips[j])>=2)++multitip;
        if(wt(bases[j])>=2)++multibase;
        if(na)++mixed;
        if(overlap)++common;
        assert(wt(bases[j])==1 || (wt(bases[j])==3 && wt(tips[j])==1));
    }
}
void gen(int G,int F,int i,int k){
    if(!nu[F])return test(G,G^F,k,nu[G]);
    for(;i<35;i++){
        int T=tri[i];
        if(!sub(T,F)||nu[F^T]+1!=nu[F])continue;
        pack[k]=T;
        gen(G,F^T,i+1,k+1);
    }
}
void pathTest(int G){
  for(int Q:tri)if(!(Q&G)){
    ++independent;
    bool hasPair=false, yes=false, no=false;
    for(int a=0;a<n;a++)if((1<<a)&verts[Q]){
      int T=verts[Q]^(1<<a);
      int b=__builtin_ctz(T),c=__builtin_ctz(T^bit(T));
      for(int x=0;x<n;x++)if(!((1<<x)&verts[Q]) && sub(edge[a][x]|edge[b][x],G))
        for(int y=0;y<n;y++)if(y!=x && !((1<<y)&verts[Q]) && sub(edge[a][y]|edge[c][y],G)){
            int H=G^(edge[a][x]|edge[b][x]|edge[a][y]|edge[c][y]);
            hasPair=true;
            if(nu[G]==nu[H])yes=true;
            else no=true;
        }
    }
    if(hasPair){
      ++twoPaths;
      if(no)++needChange;
      if(!yes)++allBlocked;
      assert(yes);
    }
  }
}
int main(){
    int h=0;
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)edge[i][j]=edge[j][i]=1<<h++;
    vector<int> big;
    h=0;
    for(int s=0;s<1<<n;s++){
        int Q=0;
        for(int i=0;i<n;i++)if((s>>i)&1)for(int j=0;j<i;j++)if((s>>j)&1)Q|=edge[i][j];
        clique[s]=Q;verts[Q]=s;
        if(wt(s)==3)tri[h++]=Q;
        if(wt(s)==4||wt(s)==5)big.push_back(Q);
    }
    assert(h==35);
    for(int G=0;G<N;G++){
        for(int T:tri)if(sub(T,G)){
            nu[G]=max(int(nu[G]),1+nu[G^T]);
            if(!tau[G]){
                tau[G]=M;
                for(int x=T;x;x^=bit(x))tau[G]=min(int(tau[G]),1+tau[G^bit(x)]);
            }
        }
        owners=0;
        for(int Q:big)if(sub(Q,G))active[owners++]=Q;
        auto count=cases;full=false;
        gen(G,G,0,0);
        assert(cases>count);
        if(full)pathTest(G);
    }
    cout<<"Graphs "<<N<<" max packings "<<cases<<" | r=0 "<<noowners<<" r=1 "<<singleowners
        <<" one+ units "<<activecount<<" shared "<<shared<<"\nExceptional owners "<<singles<<" pages "<<pages
        <<" multitip "<<multitip<<" multibase "<<multibase<<" active with units "<<mixed<<" active with overlaps "<<common<<"\n";
    cout<<"residual graph-triples "<<independent<<" two paths "<<twoPaths<<" first choice can fail "<<needChange<<" every choice fails "<<allBlocked<<"\n";
    // b=1 c=2 x=3 y=4 i=5 j=6 a=0
    int F=clique[2+8+32+64]|clique[4+16+32+64]|edge[0][3]|edge[0][4];
    int forbid=edge[0][3]|edge[0][4]|edge[1][3]|edge[2][4];
    int alt=edge[0][3]|edge[1][3]|edge[1][5]|edge[2][5];
    int G=F|clique[7];
    cout<<"example nu(F) "<<int(nu[F])<<", tau(F) "<<int(tau[F])<<", first "<<int(nu[F&~forbid])<<", alternate "<<int(nu[F&~alt])<<", nu(G) "<<int(nu[G])<<"\n";
}
