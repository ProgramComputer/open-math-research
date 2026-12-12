// Construct each pair as a graph on 17 slots. Take every signature directly
// in its observing vertex's link and optimize a matching on both sides at once.
#include <algorithm>
#include <array>
#include <bit>
#include <climits>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using Bits=unsigned;
using Graph=std::array<Bits,17>;
using Row=std::array<int,6>;
struct Case {int id; Row left,right; std::array<int,5> demand;};
void require(bool t,const char* s) {if(!t)throw std::runtime_error(s);}
Bits one(int v) {return 1U<<v;}
void edge(Graph& G,int a,int b) {G[a]|=one(b);G[b]|=one(a);}
std::vector<int> vertices(Bits mask) {
    std::vector<int> out;
    while(mask){out.push_back(std::countr_zero(mask));mask&=mask-1;}
    return out;
}
int inside(const Graph& G,Bits s) {
    int count=0;
    for(Bits t=s;t;t&=t-1) count+=std::popcount(s&G[std::countr_zero(t)]);
    return count/2;
}
int encode_side(const Graph& g,const std::vector<int>& common,Bits private_set) {
    auto order=vertices(private_set);
    int best=INT_MAX;
    do {
        int word=order.size()*4+int(inside(g,private_set)>0);
        for(int c:common) {
            int s=0;
            for(int i=0;i<int(order.size());i++)
                if(g[c]&one(order[i]))s+=1<<i;
            word=4*word+s;
        }
        if(common.size()==2)word*=4;
        best=std::min(best,word);
    } while(std::next_permutation(order.begin(),order.end()));
    return best;
}
int visible(const Graph& g,int observer,int a,int b) {
    require((g[observer]&one(a))&&(g[observer]&one(b))&&(g[a]&one(b)),"not an observed edge");
    Bits U=g[observer]&g[a]&~one(b),V=g[observer]&g[b]&~one(a),C=U&V;
    U^=C;V^=C;
    const int k=std::popcount(C);
    if(k<2||k>3||inside(g,C)||std::popcount(U)>4-k||std::popcount(V)>4-k)return -1;
    int best=INT_MAX;
    auto common=vertices(C);
    do {
        int x=encode_side(g,common,U),y=encode_side(g,common,V);
        if(x>y)std::swap(x,y);
        best=std::min(best,((k*1024+x)*1024)+y);
    } while(std::next_permutation(common.begin(),common.end()));
    return best;
}
#include <functional>
using Edge=std::pair<int,int>;
using Matching=std::vector<Edge>;
// Test independent sets of G minus a specified nonempty matching.
// Buying that matching's rim edges and the complement center spokes
// costs at most two units per packed (center, matching-edge) triangle.
bool has_independent(const Graph& g,Bits left,int target) {
    if(target<=0)return true;
    if(std::popcount(left)<target)return false;
    int u=std::countr_zero(left);Bits rem=left^one(u);
    return has_independent(g,rem&~g[u],target-1)||has_independent(g,rem,target);
}
bool cone_matching(Graph& saved,Bits free,int k,int n) {
    if(!free)return k && has_independent(saved,(one(n)-1),n-k);
    int a=std::countr_zero(free);Bits rest=free^one(a);
    for(int b:vertices(saved[a]&rest)) {
        saved[a]^=one(b);saved[b]^=one(a);
        bool yes=cone_matching(saved,rest^one(b),k+1,n);
        saved[a]|=one(b);saved[b]|=one(a);
        if(yes)return true;
    }
    return cone_matching(saved,rest,k,n);
}
bool five(const Graph& can,Bits free,int need) {
    if(need==0)return true;
    if(std::popcount(free)<2*need)return false;
    int v=std::countr_zero(free);Bits rest=free^one(v);
    for(Bits n=rest&can[v];n;n&=n-1)if(five(can,rest^(n&-n),need-1))return true;
    return five(can,rest,need);
}
void all(const Graph& can,Bits free,Matching& m,const std::function<void(const Matching&)>& cb) {
    if(m.size()==5){cb(m);return;}
    if(std::popcount(free)<2*(5-int(m.size())))return;
    int v=std::countr_zero(free);Bits rest=free^one(v);
    for(int b:vertices(can[v]&rest)) {
        m.emplace_back(v,b);all(can,rest^one(b),m,cb);m.pop_back();
    }
    all(can,rest,m,cb);
}
int main(int argc,char** argv) {
    if(argc!=3)return 2;
    int n=std::stoi(argv[1]);Bits full=one(n)-1;
    std::ifstream w(argv[2]);int signature,wt;std::map<int,int> weight;
    while(w>>signature>>wt)weight[signature]=wt;
    require(weight.size()==92,"signature table");
    std::string code;long graphs=0,ordinary=0,eligible=0,supported=0,marked=0,retained=0,heavy=0,cone=0;
    while(std::getline(std::cin,code)){
        require(code.size()==1+((n*(n-1)/2+5)/6)&&code[0]-63==n,"graph6");
        auto g=Graph{};int bit=0;
        for(int b=1;b<n;b++)for(int a=0;a<b;a++,bit++)if((code[1+bit/6]-63)&(32>>(bit%6)))edge(g,a,b);
        graphs++;
        bool allowed=true;
        for(int u=0;u<n&&allowed;u++) {
            int d=std::popcount(g[u]);require(d>=2&&d<=5,"geng degree limits");
            allowed=inside(g,g[u])<=5;
        }
        if(!allowed)continue;
        ordinary++;
        Graph can{};
        for(int a=0;a<n;a++)for(Bits bs=g[a]&~(one(a+1)-1);bs;bs&=bs-1) {
            int b=std::countr_zero(bs);Bits c=g[a]&g[b];int count=std::popcount(c);
            if((count==2||count==3)&&!inside(g,c))edge(can,a,b);
        }
        if(!five(can,full,5))continue;
        eligible++;
        Graph H=g,G2{};for(int v=0;v<n;v++)edge(H,n,v);
        std::array<std::array<int,11>,11> costs{};
        for(int a=0;a<n;a++)for(int b:vertices(can[a]))if(a<b) {
            auto it=weight.find(visible(H,n,a,b));
            if(it!=weight.end()){edge(G2,a,b);costs[a][b]=it->second;}
        }
        bool any=false;std::vector<std::pair<Matching,int>> high;Matching m;
        all(G2,full,m,[&](const Matching& z){
            int sum=0;for(const auto& [a,b]:z)sum+=costs[a][b];
            any=true;marked++;if(sum>144)high.emplace_back(z,sum);
        });
        if(any)supported++;
        if(high.empty())continue;
        heavy+=high.size();
        if(cone_matching(g,full,0,n)){cone+=high.size();continue;}
        for(const auto& [es,v]:high){
            std::cout<<code<<" "<<v;
            for(const auto& [a,b]:es)std::cout<<" "<<a<<" "<<b;
            std::cout<<'\n';retained++;
        }
    }
    std::cerr<<n<<" generated "<<graphs<<" ordinary "<<ordinary<<" eligible "<<eligible
             <<" supported before cone "<<supported<<" matchings "<<marked
             <<" over 144 "<<heavy<<" cone reductions "<<cone<<" final "<<retained<<'\n';
}
