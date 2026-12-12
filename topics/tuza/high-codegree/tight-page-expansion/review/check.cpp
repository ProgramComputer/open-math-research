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
Graph construct(const Row& A,const Row& B) {
    Graph g{};edge(g,0,1);
    for(int t=2;t<=6;t++) {
        for(int c:{0,1})edge(g,c,t);
        if(t<5) for(int v=5;v<7;v++)edge(g,t,v);
    }
    int c=0;
    for(const Row& site:{A,B}) {
        int off=7+5*c,k=0;
        for(int v=0;v<5;v++) for(int w=v+1;w<5;w++,k++)
            if(site[0]&(1<<k))edge(g,off+v,off+w);
        for(int t=0;t<5;t++)
            for(int v=0;v<5;v++) if(site[t+1]&(1<<v))edge(g,t+2,off+v);
        for(int v=0;v<5;v++) if(g[off+v])edge(g,c,off+v);
        c++;
    }
    return g;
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
struct Candidate {int a,b,sig;};
struct Matcher {
    std::array<Bits,17> across{};
    std::array<std::array<int,17>,17> w{};
    int solve(Bits available) const {
        if(!available)return 0;
        int u=std::countr_zero(available);
        Bits rest=available^one(u);
        int best=solve(rest);
        for(Bits n=rest&across[u]; n; n&=n-1) {
            int v=std::countr_zero(n);
            best=std::max(best,w[u][v]+solve(rest^one(v)));
        }
        return best;
    }
};
int main(int argc,char** argv) {
    if(argc<6)return 2;
    std::ifstream source(argv[1]), holes_file(argv[2]);
    std::set<int> holes;int tmp;
    while(holes_file>>tmp)holes.insert(tmp);
    require(holes.size()==4,"missing tight Hall exceptions");
    int id=0,adjacent=0,full=0,removed=0;std::set<Row> sites;
    std::vector<Case> cases;
    std::set<int> codes;Case row;
    while(source>>row.left[0]) {
        for(int i=1;i<6;i++)source>>row.left[i];
        for(int& z:row.right)source>>z;
        require(bool(source),"truncated source");
        auto g=construct(row.left,row.right);
        bool other=false;
        for(int c:{0,1})for(int v:vertices(g[c]&~one(1-c))) {
            int n=inside(g,g[c]&g[v]);
            require(n<=6,"overdense edge");if(n==6)other=true;
        }
        row.id=id++;
        if(other){adjacent++;continue;}
        if(std::popcount(g[0])!=11||std::popcount(g[1])!=11)continue;
        full++;
        if(holes.count(row.id)){removed++;continue;}
        sites.insert(row.left);sites.insert(row.right);
        for(int v=2;v<7;v++) {
            int t=visible(g,v,0,1);
            require(t>=0,"invalid demand geometry");
            row.demand[v-2]=t;codes.insert(t);
        }
        cases.push_back(row);
    }
    require(id==100119&&adjacent==712&&full==98321&&removed==4&&cases.size()==98317,"wrong row selection");
    std::vector<int> unique(codes.begin(),codes.end());
    require(unique.size()==92,"wrong signature count");
    std::ofstream out(argv[3]);
    for(int x:unique)out<<x<<'\n';
    std::map<int,int> index;
    for(int i=0;i<int(unique.size());i++)index[unique[i]]=i;
    std::vector<std::vector<int>> weights;
    for(int i=5;i<argc;i++) {
        std::ifstream in(argv[i]);std::vector<int> arr;int v;
        while(in>>v){require(v>=0,"negative potential");arr.push_back(v);}
        require(arr.size()==codes.size(),"potential dimension");
        weights.push_back(arr);
    }
    std::vector<int> minimum(weights.size(),INT_MAX),first(weights.size());
    std::vector<long> attained(weights.size());
    std::array<long,23> visible_counts{};
    for(const auto& z:cases) {
        auto g=construct(z.left,z.right);
        std::vector<Candidate> cand;
        for(int c:{0,1}) {
            auto n=vertices(g[c]&~one(1-c));
            for(int a:n)for(int b:n) if(a<b && (g[a]&one(b))) {
                if(a<7 && b<7)continue;
                int t=visible(g,c,a,b);
                auto it=index.find(t);
                if(it!=index.end())cand.push_back({a,b,it->second});
            }
        }
        visible_counts.at(cand.size())++;
        for(int k=0;k<int(weights.size());k++) {
            const auto& w=weights[k];
            int d=0; for(int t:z.demand)d+=w[index.at(t)];
            Matcher m;Bits active=0;
            for(const auto& [a,b,s]:cand) {
                if(!w[s])continue;
                require(!m.w[a][b],"same supplied edge twice");
                m.across[a]|=one(b);m.across[b]|=one(a);
                m.w[a][b]=m.w[b][a]=w[s];active|=one(a)|one(b);
            }
            const int diff=d-m.solve(active);
            if(diff<minimum[k]){minimum[k]=diff;first[k]=z.id;attained[k]=0;}
            if(diff==minimum[k])attained[k]++;
        }
    }
    std::cout<<id<<" initial, "<<adjacent<<" adjacent, "<<full<<" full, "<<removed<<" tight Hall exclusions, "
             <<cases.size()<<" final, "<<sites.size()<<" sites, "<<codes.size()<<" demand signatures\n";
    std::cout<<"candidate edge counts";
    for(int i=0;i<int(visible_counts.size());i++)if(visible_counts[i])std::cout<<" "<<i<<"="<<visible_counts[i];
    std::cout<<'\n';
    std::ofstream result(argv[4]);
    for(int d:minimum)result<<d<<'\n';
    for(int k=0;k<int(weights.size());k++)
        std::cout<<"minimum "<<minimum[k]<<" on "<<attained[k]<<" pairs, first "<<first[k]<<", max weight "
                 <<*std::max_element(weights[k].begin(),weights[k].end())<<'\n';
}
