// Replay extensions of a certified packing across one incomplete hub link.
// Vertices 0..3 represent fresh neighbors, and 4..8 represent old anchors.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <stdexcept>
#include <vector>

using Mask = unsigned;
constexpr Mask fresh = 15;
constexpr int n_old = 17;
using Old = std::array<Mask, n_old>;
using Fresh = std::array<Mask, 4>;
using Link = std::array<Mask, 9>;
struct Witness {Mask occupied, selected; int deficit;};

struct Checker {
    Link link{};
    std::array<int,512> memo{};
    Mask active = 0;

    int matching(Mask available) {
        if (!(available & fresh)) return 0;
        int& value = memo[available];
        if (value >= 0) return value;
        unsigned i = std::countr_zero(available & fresh);
        Mask rest = available ^ (1u << i);
        value = matching(rest);
        for (Mask a = link[i] & rest; a; a &= a-1) {
            value = std::max(value, 1 + matching(rest ^ (a & -a)));
        }
        return value;
    }

    bool accepts(Witness w) {
        // Q marks fresh hub spokes to select. Any rim it leaves uncovered
        // must be selected and packed. These mandatory edges have to form
        // a matching. Enlarge it to pay the old deficit plus |Q|.
        for (Mask q = active;; q = (q-1) & active) {
            int target = w.deficit + std::popcount(q);
            if (target <= std::popcount(active)) {
                Mask unused = active | ((31u ^ w.occupied) << 4);
                Mask uncovered = (active ^ q) | ((31u ^ w.selected) << 4);
                bool possible = true;
                int forced = 0;
                for (Mask live = uncovered & fresh; live && possible; live &= live-1) {
                    unsigned u = std::countr_zero(live);
                    Mask edges = link[u] & uncovered & ~((2u << u)-1u);
                    if (!edges) continue;
                    Mask ends = (1u << u) | edges;
                    if (!std::has_single_bit(edges) || (unused & ends) != ends) possible=false;
                    else { unused ^= ends; ++forced; }
                }
                if (possible && (forced >= target || matching(unused) >= target-forced)) return true;
            }
            if (q == 0) break;
        }
        return false;
    }

    bool set_link(const Fresh& anchors, const Fresh& internal) {
        link.fill(0); active=0;
        for (unsigned j=0; j<4; ++j) {
            link[j] = internal[j] | (anchors[j] << 4);
            int d=std::popcount(link[j]);
            if (d==1 || d>5) return false;
            if (d) active |= 1u << j;
        }
        memo.fill(-1);
        return true;
    }
};

bool over_book(Old old, unsigned hub, const std::array<unsigned,5>& anchors,
               const Checker& c) {
    std::array<Mask,21> graph{};
    std::copy(old.begin(),old.end(),graph.begin());
    auto join=[&](unsigned u,unsigned v){graph[u]|=1u<<v;graph[v]|=1u<<u;};
    for (unsigned j=0;j<4;++j) {
        if (!(c.active & (1u<<j))) continue;
        join(hub,17+j);
        for(unsigned a=0;a<5;++a) if(c.link[j] & (1u<<(4+a))) join(17+j,anchors[a]);
        for(unsigned k=0;k<j;++k) if(c.link[j] & (1u<<k)) join(17+j,17+k);
    }
    for (unsigned u=0;u<21;++u)
        for (unsigned v=u+1;v<21;++v)
            if ((graph[u] & (1u<<v)) && std::popcount(graph[u]&graph[v])>5) return true;
    return false;
}

void check(unsigned id,int cross,unsigned hub) {
    Old old{};
    for (Mask& a:old) std::cin>>a;
    std::array<unsigned,5> anchors{};
    for (auto& a:anchors) std::cin>>a;
    unsigned count; std::cin>>count;
    std::vector<Witness> witnesses(count);
    for (auto& w:witnesses) std::cin>>w.occupied>>w.selected>>w.deficit;
    if (!std::cin) throw std::runtime_error("malformed input");
    std::sort(witnesses.begin(),witnesses.end(),[](const Witness& a,const Witness& b){
        int x=3*a.deficit-std::popcount(a.selected)+std::popcount(a.occupied);
        int y=3*b.deficit-std::popcount(b.selected)+std::popcount(b.occupied);
        return x<y;
    });
    std::vector<Fresh> internal(64);
    for(unsigned m=0;m<64;++m){
        unsigned bit=0;
        for(unsigned a=0;a<4;++a) for(unsigned b=a+1;b<4;++b,++bit)
            if(m & (1u<<bit)){internal[m][a]|=1u<<b;internal[m][b]|=1u<<a;}
    }
    Fresh a{};
    unsigned tested=0,violations=0,gaps=0;
    for(a[0]=0;a[0]<32;++a[0]) for(a[1]=a[0];a[1]<32;++a[1])
    for(a[2]=a[1];a[2]<32;++a[2]) for(a[3]=a[2];a[3]<32;++a[3]) {
        bool legal=true;
        for(unsigned k=0;k<5;++k) {
            int degree=std::popcount(old[anchors[k]] & old[hub]);
            for(auto neighbors:a) degree+=(neighbors>>k)&1u;
            if(degree<2 || degree>5)legal=false;
        }
        if(!legal)continue;
        Checker checker;
        for(unsigned m=0;m<64;++m) {
            if(!checker.set_link(a,internal[m]))continue;
            ++tested;
            bool covered=std::any_of(witnesses.begin(),witnesses.end(),
                            [&](Witness w){return checker.accepts(w);});
            if(covered)continue;
            if(over_book(old,hub,anchors,checker)){++violations;continue;}
            if (++gaps<=2)std::cerr<<"uncovered "<<id<<" "<<cross<<" "<<a[0]<<" "<<a[1]<<" "<<a[2]<<" "<<a[3]<<" "<<m<<"\n";
        }
    }
    std::cout<<id<<' '<<cross<<' '<<count<<' '<<tested<<' '<<violations<<' '<<gaps<<std::endl;
}
int main() {
    unsigned id,hub; int cross;
    while(std::cin>>id>>cross>>hub)check(id,cross,hub);
    return std::cin.eof()?0:1;
}
