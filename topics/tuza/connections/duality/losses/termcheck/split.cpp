#include <cassert>
#include <algorithm>
#include <iostream>
#include <vector>
using namespace std;
constexpr int n=6,k=15,z=1<<k,F=z-1;
int edge[n][n],T[z],N[z],h[z],t[z],p[z];
vector<int> tri;
vector<pair<int,int>> packings;
void search(int i,int s,int ntri){
    packings.emplace_back(s,ntri);
    for(int j=i;j<(int)tri.size();j++)if(!(s&tri[j]))search(j+1,s|tri[j],ntri+1);
}
#define subs(x,S) for(int x=(S);x>=0;x=(x-1)&(S))if(x || !x)
int bits(int x){return __builtin_popcount(x);}
int main(){
    int e=1;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){edge[i][j]=edge[j][i]=e;e*=2;}
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int l=j+1;l<n;l++)tri.push_back(edge[i][j]|edge[j][l]|edge[l][i]);
    search(0,0,0);
    for(int G=0;G<z;G++){
        int opt=1000;
        for(int a:tri)if(!(a&~G)){
            N[G]=max(N[G],1+N[G^a]);
            if(opt==1000)for(int y=a;y;y&=y-1)opt=min(opt,1+T[G^(y&-y)]);
        }
        T[G]=opt<1000?opt:0;
        assert(T[G]<=2*N[G]);
    }
    int ambient=0,underlying=0,hastriangle=0,zerodelta=0,mindelta=0;
    for(int u=1;u<=n;u++)for(int v=u;v<=n;v++){
        int CM=0,LM=0,discard=0;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
            if(i<u){if(j<v)CM|=edge[i][j];else discard|=edge[i][j];}
            else if(j<v)LM|=edge[i][j];
        }
        for(int G=0;G<z;G++)if(!(G&discard)){
            int C=G&CM,L=G&LM,J=G&~CM;
            int upper=1000,lower=0;
            for(int X=L;;X=(X-1)&L){
                if(!T[L^X])upper=min(upper,T[J^X]+bits(X)+T[C|(L^X)]);
                if(!X)break;
            }
            for(auto [D,b]:packings)if(!(D&~(C|L)))lower=max(lower,b+N[J^(D&L)]);
            assert(upper==T[G] && lower==N[G]);ambient++;
            if(v!=n)continue;
            underlying++;
            hastriangle+=bool(T[L]);
            for(int X=L;;X=(X-1)&L){
                h[X]=0;
                for(int K=L^X;;K=(K-1)&(L^X)){
                    if(!T[K])h[X]=max(h[X],T[C|K]);
                    if(!K)break;
                }
                if(!X)break;
            }
            int delta=1000;
            for(auto [D,b]:packings)if(!(D&~G))delta=min(delta,bits(L&D)+h[L&D]-2*b);
            if(!delta)zerodelta++;
            mindelta=min(mindelta,delta);
            int A=100+(delta&1);
            for(int X=L;;X=(X-1)&L){
                t[X]=A-bits(X)-h[X];
                if(!X)break;
            }
            upper=1000;lower=0;
            for(int X=L;;X=(X-1)&L){
                p[X]=0;
                for(auto [D,b]:packings)if(!(D&~(L^X)))p[X]=max(p[X],b+(t[X|D]+1)/2);
                assert(0<=p[X] && p[X]<=t[X] && t[X]<=2*p[X]);
                int best=1000;
                for(int K=L^X;;K=(K-1)&(L^X)){
                    if(!T[K])best=min(best,bits((L^X)^K)+t[L^K]);
                    if(!K)break;
                }
                assert(best==t[X]);
                for(int a:tri)if(!(a&~(L^X)))assert(p[X|a]<=p[X]-1);
                for(int d=L^X;d;d&=d-1){
                    int Y=X|(d&-d);
                    assert(0<=t[X]-t[Y] && t[X]-t[Y]<=1);
                    assert(0<=p[X]-p[Y] && p[X]-p[Y]<=1);
                }
                if(!T[L^X])upper=min(upper,t[X]+bits(X)+T[C|(L^X)]);
                if(!X)break;
            }
            for(auto [D,b]:packings)if(!(D&~G))lower=max(lower,b+p[D&L]);
            assert(upper==A && upper-2*lower==delta);
        }
    }
    cout<<ambient<<" ambient cases, "<<underlying<<" local, "<<hastriangle<<" with boundary triangles, "<<zerodelta<<" zero delta, min "<<mindelta<<"\n";
}
