// Decide extension directly by choosing selected fresh spokes and forcing all
// uncovered new rim edges into a single matching. All arithmetic is integral.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <stdexcept>
#include <vector>
using Bits=unsigned;
using Graph=std::array<Bits,21>;
using Rim=std::array<Bits,9>;
Bits bit(int x){return 1U<<x;}
void put(Graph& g,int a,int b){g[a]|=bit(b);g[b]|=bit(a);}
bool over_book(const Graph& g){
    for(int a=0;a<int(g.size());a++)for(auto t=g[a]>>(a+1);t;t&=t-1){
        int b=a+1+std::countr_zero(t);
        if(std::popcount(g[a]&g[b])>5)return true;
    }
    return false;
}
bool augment(const Rim& g,Bits rem,int n){
    if(n<=0)return true;
    if(std::popcount(rem&480)<n||std::popcount(rem)<2*n)return false;
    // Every new rim contains a fresh position; branch on one such vertex.
    int u=std::countr_zero(rem&480);
    auto rest=rem^bit(u);
    for(auto t=rest&g[u];t;t&=t-1)if(augment(g,rest^(t&-t),n-1))return true;
    return augment(g,rest,n);
}
struct Old {Bits blocked,selected;int deficit;};
bool extend(const Rim& g,Bits active,const Old& o){
    Bits all=active|31U;
    for(Bits q=active;;q=(q-1)&active){
        int target=o.deficit+std::popcount(q);
        if(target<=std::popcount(active)){
            Bits uncovered=all&~(q|o.selected),used=0;
            bool compatible=true;
            for(Bits vs=uncovered;vs;vs&=vs-1){
                int v=std::countr_zero(vs);
                Bits neigh=g[v]&uncovered;
                if(!neigh)continue;
                if(std::popcount(neigh)>1 || (bit(v)&o.blocked)){
                    compatible=false;break;
                }
                used|=bit(v);
            }
            if(compatible && augment(g,all&~(o.blocked|used),target-std::popcount(used)/2))return true;
        }
        if(!q)return false;
    }
}
int main(){
    int i,z,r;
    while(std::cin>>i>>z>>r){
        Graph base{};
        for(int v=0;v<17;v++)std::cin>>base[v];
        std::array<int,5>A{};
        for(int& a:A)std::cin>>a;
        int s;std::cin>>s;
        std::vector<Old>w(s);for(auto& o:w)std::cin>>o.blocked>>o.selected>>o.deficit;
        if(!std::cin)throw std::runtime_error("truncated input");
        std::sort(w.begin(),w.end(),[](const Old&a,const Old&b){
            if(a.deficit!=b.deficit)return a.deficit<b.deficit;
            return std::popcount(a.blocked)<std::popcount(b.blocked);
        });
        if(over_book(base)){std::cout<<i<<" "<<r<<" old-book\n";continue;}
        long total=0,pass=0,book=0,uncovered=0;unsigned first=0;
        // Use k actual (nonvacant) fresh neighbors. Enumerate sorted anchor
        // incidence masks of length k, including legitimate zero-contact rows.
        for(int k=0;k<=4;k++){
            std::array<Bits,4> rows{};
            auto visit=[&](auto&& self,int j,Bits low)->void{
                if(j<k){
                    for(Bits a=low;a<32;a++){rows[j]=a;self(self,j+1,a);}
                    return;
                }
                for(int a=0;a<5;a++){
                    int d=std::popcount(base[z]&base[A[a]]);
                    for(int h=0;h<k;h++)d+= (rows[h]>>a)&1;
                    if(d<2||d>5)return;
                }
                const int m=k*(k-1)/2;
                for(int internal=0;internal<(1<<m);internal++){
                    Rim g{};Bits active=0;
                    for(int v=0;v<k;v++){
                        active|=bit(5+v);
                        g[5+v]=rows[v];
                        for(int a=0;a<5;a++)if(rows[v]&bit(a))g[a]|=bit(5+v);
                    }
                    int h=0;
                    for(int a=0;a<k;a++)for(int b=a+1;b<k;b++,h++)if(internal&bit(h)){
                        g[5+a]|=bit(5+b);g[5+b]|=bit(5+a);
                    }
                    bool valid=true;
                    for(int a=0;a<k;a++){int d=std::popcount(g[5+a]);if(d<2||d>5){valid=false;break;}}
                    if(!valid)continue;
                    total++;
                    bool seen=false;
                    for(const auto& o:w)if(extend(g,active,o)){seen=true;break;}
                    if(seen){pass++;continue;}
                    Graph joined=base;
                    for(int a=0;a<k;a++){
                        put(joined,z,17+a);
                        for(int b=0;b<5;b++)if(rows[a]&bit(b))put(joined,17+a,A[b]);
                        for(int b=a+1;b<k;b++)if(g[5+a]&bit(5+b))put(joined,17+a,17+b);
                    }
                    if(over_book(joined)){book++;continue;}
                    if(!uncovered){
                        first=internal;
                        for(int a=3;a>=0;a--)first=(first<<5)|rows[a];
                    }
                    uncovered++;
                }
            };
            visit(visit,0,0);
        }
        std::cout<<i<<" "<<r<<" "<<total<<" "<<pass<<" "<<book<<" "<<uncovered<<" "<<first<<"\n"<<std::flush;
    }
}
