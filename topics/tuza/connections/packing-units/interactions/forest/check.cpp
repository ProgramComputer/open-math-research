// Regression for the forest statement on all labelled seven-vertex graphs.
// Enumerate maximum packings and compute the minimum triangle cover independently.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = unsigned;
using Count = std::uint64_t;
constexpr int n = 7;
constexpr int m = n * (n - 1) / 2;
constexpr Mask ng = 1u << m;
constexpr Mask nv = 1u << n;
constexpr int max_pack = m / 3;
int size_of(Mask x) { return __builtin_popcount(x); }
int index_of(Mask x) { return __builtin_ctz(x); }
Mask first(Mask x) { return x & -x; }
Mask pair_bit[n][n], clique[nv];
struct Face { Mask v, e; };
std::vector<Face> triples, cliques, on_edge[m];
unsigned char nu[ng], tau[ng];
Mask branch_bit[ng];
std::array<Face, max_pack> packing, exceptional;
Count total, forest, unit_overlap, type3, stars, marked, equal, long_trees, several_types, exterior_pairs;
std::array<Count, max_pack+1> distribution;

void check(Mask g, int k) {
    ++total;
    Mask all=0, owned=0, units=0;
    std::array<Mask, max_pack> unit_support{}; int unit_count=0;
    for(int i=0;i<k;++i) all |= packing[i].e;
    bool overlap=false;
    for(auto q:cliques) {
        if((g&q.e)!=q.e) continue;
        Mask inside=0;
        for(int i=0;i<k;++i) {
            auto e=packing[i].e;
            if((e&q.e)==e) inside |= e;
        }
        if((all&q.e)!=inside || size_of(inside)!=3*(size_of(q.v)-3)) continue;
        assert(!(owned & inside));
        owned |= inside;
        if(q.e&units) overlap=true;
        units |= q.e;
        unit_support[unit_count++]=q.v;
    }
    int r=0;
    for(int i=0;i<k;++i) if(!(owned & packing[i].e)) exceptional[r++]=packing[i];
    // Detect cycles by incremental connected components.
    Mask comp[max_pack]={};
    int largest=0;
    for(int i=0;i<r;++i) {
        comp[i]=1u<<i;
        for(int j=0;j<i;++j) if(exceptional[i].v & exceptional[j].v) {
            if(comp[i]&comp[j]) return;
            Mask merged=comp[i]|comp[j];
            for(int h=0;h<=i;++h) if(comp[h]&merged) comp[h]=merged;
        }
        largest=std::max(largest,size_of(comp[i]));
    }
    ++forest;
    ++distribution[r];
    if(largest>=3) ++long_trees;
    if(overlap) ++unit_overlap;
    int count=0;
    for(int i=0;i<r;++i) if(index_of(comp[i])==i) ++count;
    assert(tau[g]<=2*k-(count+1)/2);
    assert((tau[g]==2*k)==(r==0&&!overlap));
    if(tau[g]==2*k) ++equal;
    Mask d=all^owned, base[max_pack]={}, tips[max_pack]={};
    for(auto t:triples) if((g&t.e)==t.e && size_of(t.e&d)==1) {
        for(int i=0;i<r;++i) if(exceptional[i].e&t.e) {
            base[i]|=exceptional[i].e&t.e;
            tips[i]|=t.v&~exceptional[i].v;
        }
    }
    for(int i=0;i<r;++i) if(size_of(base[i])>=2) {
        assert(size_of(tips[i])==1 && size_of(base[i])==3);
        ++type3;
        if(r>=2) ++several_types;
    }
    for(int i=0;i<r;++i) for(int j=0;j<i;++j) {
        auto a=exceptional[i], b=exceptional[j];
        Mask v=a.v&b.v;
        if(!v) continue;
        Mask x=0,y=0,resx=0,resy=0;
        for(Mask p=a.v^v;p;p-=first(p)) for(Mask q=b.v^v;q;q-=first(q)) {
            Mask w=first(p), z=first(q);
            if(!(g&clique[w|z])) continue;
            assert(!(d&clique[w|z]));
            x|=w; y|=z;
            if((base[i]&clique[v|w])||(base[j]&clique[v|z])) continue;
            resx|=w; resy|=z;
        }
        if(size_of(base[i])==3) assert(size_of(x)<=1);
        if(size_of(base[j])==3) assert(size_of(y)<=1);
        if((size_of(x)==1&&size_of(y)==2)||(size_of(y)==1&&size_of(x)==2)) ++stars;
        if(size_of(resx)==2 && size_of(resy)==2 && base[i] && base[j]) {
            ++marked;
            auto outside=(tips[i]|tips[j])&~(a.v|b.v);
            if(outside) for(Mask p=x;p;p-=first(p)) for(Mask q=y;q;q-=first(q)) {
                auto w=first(p),z=first(q);
                if(!(g&clique[w|z]) || !(g&clique[(x^w)|(y^z)])) continue;
                if(w!=first(x)) continue; // Count each matching once.
                ++exterior_pairs;
                bool witness=false;
                for(int s=0;s<unit_count;++s) for(int t=0;t<unit_count;++t) {
                    auto h=unit_support[s],l=unit_support[t];
                    if(size_of(h)==4 && size_of(l)==4 && (h&(a.v|b.v))==(w|z)
                        && (l&(a.v|b.v))==((x^w)|(y^z)) && size_of(h&l)==2) witness=true;
                }
                assert(witness);
            }
        }
    }
}

void enumerate(Mask original, Mask g, int k) {
    if(!nu[g]) { check(original,k); return; }
    auto e=branch_bit[g];
    if(nu[g^e]==nu[g]) enumerate(original,g^e,k);
    for(auto t:on_edge[index_of(e)]) if((g&t.e)==t.e && nu[g^t.e]+1==nu[g]) {
        packing[k]=t;
        enumerate(original,g^t.e,k+1);
    }
}

int main() {
    int id=0;
    for(int a=0;a<n;++a) for(int b=0;b<a;++b) {
        pair_bit[a][b]=pair_bit[b][a]=1u<<id++;
    }
    for(Mask v=0;v<nv;++v) {
        for(int a=0;a<n;++a) if(v>>a&1u)
            for(int b=0;b<a;++b) if(v>>b&1u) clique[v]|=pair_bit[a][b];
        auto e=clique[v];
        if(size_of(v)==3) {
            triples.push_back({v,e});
            for(Mask bits=e;bits;bits-=first(bits)) on_edge[index_of(bits)].push_back({v,e});
        }
        if(size_of(v)==4 || size_of(v)==5) cliques.push_back({v,e});
    }
    for(Mask g=0;g<ng;++g) {
        for(auto t:triples) if((g&t.e)==t.e) {
            // Every cover hits t. Every packing skips our chosen edge or uses it once.
            tau[g]=m;
            for(Mask h=t.e;h;h-=first(h)) tau[g]=std::min<int>(tau[g],1+tau[g^first(h)]);
            Mask e=branch_bit[g]=first(t.e);
            nu[g]=nu[g^e];
            for(auto s:on_edge[index_of(e)]) if((g&s.e)==s.e)
                nu[g]=std::max<int>(nu[g],1+nu[g^s.e]);
            break;
        }
        enumerate(g,g,0);
    }
    std::cout<<"graphs "<<ng<<", maximum packings "<<total<<", forests "<<forest<<'\n';
    for(int i=0;i<=max_pack;++i) if(distribution[i])
        std::cout<<"forest packings with "<<i<<" exceptional owners "<<distribution[i]<<'\n';
    std::cout<<"forest packings with a tree of at least three owners "<<long_trees
             <<", with unit overlap "<<unit_overlap<<", equality "<<equal<<'\n';
    std::cout<<"type 3 owners "<<type3<<", among forests with at least two owners "<<several_types
             <<", two-cross stars "<<stars<<", marked pairs "<<marked<<", exterior-tip matchings "<<exterior_pairs<<'\n';
}
