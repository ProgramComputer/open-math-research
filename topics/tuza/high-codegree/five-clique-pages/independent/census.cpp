// Independent finite census of attachment multisets at a specified five-clique.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <limits>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using Mask = unsigned;
using Code = std::uint64_t;
int bits(Mask m) { return __builtin_popcount(m); }
int first(Mask m) { return __builtin_ctz(m); }
constexpr Mask clique_edges = 1023;

struct Contact {
    Mask vertices, edges;
};
struct Kernel {
    Mask occupied, purchased;
};
struct Census {
    std::vector<Contact> contacts;
    std::vector<Kernel> kernels;
    std::vector<std::array<Code,20>> orbit_weights;
    std::array<Code,20> powers{};
    std::array<unsigned,20> counts{};
    std::array<unsigned,10> books{};
    std::array<unsigned,5> center_degree{};
    std::unordered_set<Code> visited;
    std::array<int,2> representatives{}, labelled{};
    unsigned generated=0;
    std::ofstream dump;
    bool at_most_one_triple;
    explicit Census(bool unique):at_most_one_triple(unique) {
        // Triple types first, then pair types. Each is the subset of the five labels.
        for(int order:{3,2}) for(Mask v=0;v<32;++v) if(bits(v)==order) {
            Mask edges=0; int i=0;
            for(Mask e=1;e<32;++e) if(bits(e)==2) {
                if((v&e)==e) edges|=1u<<i;
                ++i;
            }
            contacts.push_back({v,edges});
        }
        std::set<Mask> unions;
        for(int a=0;a<10;++a) for(int b=0;b<a;++b)
            if(!(contacts[a].edges&contacts[b].edges))
                unions.insert(contacts[a].edges|contacts[b].edges);
        for(auto u:unions) for(int a=0;a<10;++a) {
            auto t=contacts[a]; Mask rim=0;
            for(const auto& p:contacts) if(p.vertices==(31^t.vertices)) rim=p.edges;
            kernels.push_back({u,t.edges|rim});
        }
        powers[0]=1; for(int i=1;i<20;++i) powers[i]=3*powers[i-1];
        std::array<int,5> perm{0,1,2,3,4};
        do {
            std::array<Code,20> w{};
            for(int i=0;i<20;++i) {
                Mask translated=0;
                for(int j=0;j<5;++j) if(contacts[i].vertices>>j&1) translated|=1u<<perm[j];
                for(int k=0;k<20;++k) if(contacts[k].vertices==translated) w[i]=powers[k];
            }
            orbit_weights.push_back(w);
        } while(std::next_permutation(perm.begin(),perm.end()));
    }
    bool admits() const {
        // For a candidate set M, the bitset 'reachable' indexes subsets of its
        // at most four port edges. Scan exterior vertices once; a required
        // vertex must use a free incident port and every other vertex may skip.
        for(auto [u,x]:kernels) {
            Mask free=clique_edges^u;
            bool possible=true;
            for(int i=0;i<20;++i) {
                auto p=contacts[i].edges;
                if(counts[i]&&(p&u&~x)&&!(p&free)) {possible=false;break;}
            }
            if(!possible) continue;
            std::array<Mask,4> ports;
            for(int j=0;j<4;++j) {ports[j]=free&-free; free-=ports[j];}
            for(Mask chosen=0;chosen<16;++chosen) {
                Mask m=0;
                for(int j=0;j<4;++j) if(chosen>>j&1) m|=ports[j];
                Mask occupied_unbought=(u|m)&~x;
                Mask reachable=1;
                for(int i=0;i<20&&reachable;++i) if(counts[i]) {
                    const Mask p=contacts[i].edges;
                    bool required=(p&occupied_unbought)!=0;
                    if(!required&&!(p&m)) continue;
                    for(unsigned copy=0;copy<counts[i]&&reachable;++copy) {
                        Mask next=required?0:reachable;
                        for(Mask r=reachable;r;r&=r-1) {
                            Mask used=first(r);
                            for(int j=0;j<4;++j)
                                if(!(used>>j&1)&&(ports[j]&m&p))
                                    next|=1u<<(used|(1u<<j));
                        }
                        reachable=next;
                    }
                }
                if(reachable>>chosen&1) return true;
            }
        }
        return false;
    }
    void enumerate(int i,Code code) {
        if(i==20) {
            ++generated;
            if(visited.count(code)) return;
            bool pass=admits();
            ++representatives[pass];
            Code least=std::numeric_limits<Code>::max();
            unsigned size=0;
            for(const auto& w:orbit_weights) {
                Code key=0;
                for(int k=0;k<20;++k) key+=w[k]*counts[k];
                least=std::min(least,key);
                if(visited.insert(key).second) ++size;
            }
            labelled[pass]+=size;
            if(dump.is_open()) dump<<least<<' '<<size<<' '<<pass<<'\n';
            return;
        }
        const Contact c=contacts[i];
        unsigned cap=(i<10&&at_most_one_triple)?1:2;
        for(Mask e=c.edges;e;e&=e-1) cap=std::min(cap,2-books[first(e)]);
        for(Mask v=c.vertices;v;v&=v-1) cap=std::min(cap,7-center_degree[first(v)]);
        for(unsigned n=0;n<=cap;++n) {
            counts[i]=n;
            for(Mask e=c.edges;e;e&=e-1) books[first(e)]+=n;
            for(Mask v=c.vertices;v;v&=v-1) center_degree[first(v)]+=n;
            enumerate(i+1,code+powers[i]*n);
            for(Mask e=c.edges;e;e&=e-1) books[first(e)]-=n;
            for(Mask v=c.vertices;v;v&=v-1) center_degree[first(v)]-=n;
        }
        counts[i]=0;
    }
    void run(){
        enumerate(0,0);
        if(visited.size()!=generated) throw std::logic_error("orbit/recursion disagreement");
        std::cout<<"triple multiplicity "<<(at_most_one_triple?1:2)
          <<", measured labelled "<<generated<<", reduced "<<labelled[1]
          <<", obstructed "<<labelled[0]<<", measured orbits "
          <<representatives[0]+representatives[1]<<", reduced "<<representatives[1]
          <<", obstructed "<<representatives[0]<<'\n';
    }
};
int main(int argc,char**argv) {
    bool unique=argc<2||std::string(argv[1])!="--repeat-triples";
    Census c(unique);
    if(argc==3&&std::string(argv[1])=="--dump") {
        c.dump.open(argv[2]); if(!c.dump) return 1;
    }
    c.run();
}
