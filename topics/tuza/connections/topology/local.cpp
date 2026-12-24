#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <utility>
#include <vector>
using namespace std;
using Mask = unsigned;
constexpr Mask all = (1u<<26)-1;
int first(Mask a){return __builtin_ctz(a);}
int card(Mask a){return __builtin_popcount(a);}
Mask low(Mask a){return a&(-a);}
Mask star[13],adj[26],indexEdge[13][13];
int endpoint[26][2];
using Perm = array<Mask,26>;
vector<Perm> perms;
Mask image(Mask a,const Perm& p){
    Mask b=0; for(;a;a&=a-1) b|=p[first(a)]; return b;
}
void init(){
    // Offset d in {1,5}, endpoint v, index v or 13+v
    for(int i=0;i<26;i++){
        int v=(i%13), w=(v+(i<13?1:5))%13;
        endpoint[i][0]=v; endpoint[i][1]=w;
        star[v]|=1u<<i; star[w]|=1u<<i;
        indexEdge[v][w]=indexEdge[w][v]=1u<<i;
    }
    for(int i=0;i<26;i++)adj[i]=star[endpoint[i][0]]|star[endpoint[i][1]];
    for (int a=1,r=0;r<4;r++,a=5*a%13) for(int b=0;b<13;b++){
        Perm p{};
        for(int i=0;i<26;i++){
            p[i]=indexEdge[(a*endpoint[i][0]+b)%13][(a*endpoint[i][1]+b)%13];
            assert(p[i]);
        }
        assert(image(all,p)==all);
        perms.push_back(p);
    }
}
// Cover recurrence at the first endpoint of the lowest edge.
int8_t covers[1u<<26], indices[1u<<26];
int cover(Mask a){
    if(!a)return 0;
    if(covers[a])return covers[a];
    int v=endpoint[first(a)][0];
    Mask nb=a&star[v], drop=0;
    for(Mask s=nb;s;s&=s-1) {
        int i=first(s); drop|=star[endpoint[i][0]^endpoint[i][1]^v];
    }
    return covers[a]=min(1+cover(a&~star[v]),card(nb)+cover(a&~drop));
}
array<vector<Mask>,7> faces;
void generate(Mask a,Mask used=0){
    if(!a){faces[card(used)].push_back(used);return;}
    Mask st=star[endpoint[first(a)][0]]&a;
    generate(a&~st,used);
    for(;st;st&=st-1)generate(a&~adj[first(st)],used|low(st));
}
using Word = uint64_t;
// Rank by elimination of rows of the boundary matrix from smallest column.
int rankOf(int k){
    int n=faces[k].size(), m=faces[k+1].size(), width=(m+63)/64;
    if(!m)return 0;
    vector<vector<Word>> rows(n,vector<Word>(width));
    vector<int> owner(m,-1);
    map<Mask,int> where;
    for(int i=0;i<n;i++)where[faces[k][i]]=i;
    for(int j=0;j<m;j++){
        Mask f=faces[k+1][j];
        for(Mask s=f;s;s&=s-1)rows[where.at(f^low(s))][j/64]|=Word(1)<<(j%64);
    }
    int rank=0;
    for(int i=0;i<n;i++)for(int h=0;h<width;){
        if(!rows[i][h]){++h;continue;}
        int j=64*h+__builtin_ctzll(rows[i][h]);
        if(owner[j]<0){owner[j]=i;rank++;break;}
        for(int p=h;p<width;p++)rows[i][p]^=rows[owner[j]][p];
    }
    return rank;
}
int ranks=0;
int eta(Mask a){
    if(!a)return 0;
    if(indices[a])return indices[a];
    ++ranks;
    for(auto& fs:faces)fs.clear();
    generate(a);
    int last=0,ans=99;
    for(int k=0;k<=6;++k){
        int cur=k==6?0:rankOf(k), betti=int(faces[k].size())-last-cur;
        if(a==all)cout<<"size "<<k<<" faces "<<faces[k].size()<<" rank "<<cur<<" betti "<<betti<<endl;
        assert(betti>=0);
        if(betti>0){ans=min(ans,k);if(a!=all)break;}
        last=cur;
    }
    return indices[a]=ans;
}
long long checked[2][2]={};
bool ok(Mask R,Mask D,int r,int p,Mask ends){
    checked[r-1][p]++;
    const Mask K=all^(R|D);
    const Mask H=K&~ends;
    int need=cover(K)-r-p;
    if(need<=2*((cover(H)+1)/2))return true;
    if(indices[H])return need<=2*indices[H];
    // Retain symmetry-independent enumeration. For ranks alone, relabel H.
    int i=first(R);
    for(const auto& perm:perms)if(perm[i]==1u){
        if(H)indices[H]=eta(image(H,perm));
        return need<=2*indices[H];
    }
    assert(false);return false;
}
bool works(Mask R,Mask A){
    Mask shared=A&~R,rest=all&~(A|R);
    Mask ends=adj[first(R)]|adj[first(R^low(R) ? R^low(R) : R)];
    int r=card(R);
    // Subsets in increasing integer order.
    Mask s=0;
    do{
        if(!ok(R,s,r,0,ends))return false;
        if(r==2)for(Mask t=rest;t;t&=t-1)if(!ok(R,s|low(t),2,1,ends))return false;
        s=(s-shared)&shared;
    }while(s);
    return true;
}
int main(){
    init();assert(cover(all)==9&&eta(all)==4);
    int num[3]={},orbit[3]={};
    vector<Mask> candidates;
    for(int i=0;i<26;i++)candidates.push_back(1u<<i);
    for(int i=0;i<26;i++)for(int j=0;j<i;j++)if(!(adj[i]&(1u<<j)))candidates.push_back((1u<<i)|(1u<<j));
    assert(candidates.size()==273);
    vector<bool> covered(all+1);
    int total=0;
    for(Mask S=0;S<=all;S++){
        if(card(S)!=9||covered[S])continue;
        Mask R=0;
        for(Mask c:candidates)if(works(c,S)){R=c;break;}
        if(!R){cerr<<"BAD "<<S<<endl;return 1;}
        int r=card(R);orbit[r]++;
        for(const auto& perm:perms){
            Mask T=image(S,perm);
            if(covered[T])continue;
            covered[T]=true;num[r]++;total++;
        }
    }
    assert(total==3124550);
    cout<<num[1]<<" "<<num[2]<<" "<<orbit[1]<<" "<<orbit[2]<<" ranks "<<ranks<<endl;
    cout<<"checked "<<checked[0][0]<<" "<<checked[1][0]<<" "<<checked[1][1]<<endl;
}
