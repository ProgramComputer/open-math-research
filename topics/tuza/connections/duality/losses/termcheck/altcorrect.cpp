#include <algorithm>
#include <cassert>
#include <vector>
#include <iostream>
using namespace std;
constexpr int n=9,k=14,f=1<<k;
int star[n],c[f],m[f],t[f],p[f];
int main(){
    // The link obtained by hand from the bipartite blocks.
    vector<pair<int,int>> links={{0,2},{0,3},{1,2},{1,3},{2,4},{3,5},{4,6},{4,7},{5,6},{5,7},{6,8},{7,8},{0,8},{1,8}};
    for(int e=0;e<k;e++){auto [i,j]=links[e];star[i]|=1<<e;star[j]|=1<<e;}
    vector<int> mats={0};
    for(int X=1;X<f;X++){
        int e=__builtin_ctz(X);
        auto [i,j]=links[e];
        c[X]=1+min(c[X&~star[i]],c[X&~star[j]]);
        m[X]=max(m[X^(1<<e)],1+m[X&~(star[i]|star[j])]);
        if(m[X]==__builtin_popcount(X))mats.push_back(X);
    }
    cerr<<mats.size()<<" mats "<<c[f-1]<<" cover "<<m[f-1]<<" pack"<<endl;
    for(int X=0;X<f;X++){
        int d=100;
        for(int M:mats)if(!(M&~X))d=min(d,c[X^M]-m[M]);
        if(X==f-1){
            assert(d==1);
        }else assert(d<=0);
    }
    cout<<"link has "<<mats.size()<<" matchings, values (m,c) = (4,5), all proper weak KE and full deficit 1\n";
    int count=0,sing=0,eq=0;
    for(int D=0;D<(1<<n);D++){ // D marks deleted spokes
        int inactive=0;
        for(int i=0;i<n;i++)if((D>>i)&1)inactive |=star[i];
        // Compute exact T' - 2r and N' - r for each set W of deleted rim edges.
        for(int W=f-1;W>=0;W--){
            int F=(f-1)&~(inactive|W);
            // Minimize over further rim purchases by recursion, allowing inactive rims.
            t[W]=c[F]+5-__builtin_popcount(W)-c[f-1-W];
            for(int A=f-1-W;A;A&=A-1)t[W]=min(t[W],1+t[W|(A&-A)]);
            // Maximize directly over all matchings of surviving rim with both spokes.
            p[W]=-100;
            for(int M:mats)if(!(M&~F))p[W]=max(p[W],m[M]+(26-__builtin_popcount(M|W)-c[(f-1)^(M|W)])/2-10);
            if(!D&&!W){assert(t[W]==5 && p[W]==2);}
            else {
                assert(t[W]<=2*p[W]);count++;
                if(t[W]==2*p[W])eq++;
                if(__builtin_popcount(D)+__builtin_popcount(W)==1){sing++;assert(t[W]==4 && p[W]==2);}
            }
        }
    }
    cout<<count<<" proper deletions all pass, "<<sing<<" single deletions have (T'-2r,N'-r)=(4,2), "<<eq<<" tight proper deletions\n";
}
