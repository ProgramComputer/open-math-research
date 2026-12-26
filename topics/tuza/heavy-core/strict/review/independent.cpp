// Independent check of the classification for 3 <= h-r and h <= 8.
// Use C++17 with assertions enabled. No files, graph libraries or certificates.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Use this verifier with assertions enabled
#endif
namespace {
using namespace std;
using Edge = pair<int,int>;
using Rows = array<unsigned,8>;
using Degrees = array<int,8>;

int h;
unsigned universe;
vector<Edge> pairs;
unsigned code[8][8];
unsigned sizeOf(unsigned x) { return __builtin_popcount(x); }
unsigned flag(int i) { return 1u << i; }
unsigned asMask(Edge e) { return flag(e.first) | flag(e.second); }

vector<Edge> decode(unsigned word) {
    vector<Edge> result;
    for (unsigned i=0; i<pairs.size(); ++i)
        if (word & flag(i)) result.push_back(pairs[i]);
    return result;
}

unsigned remap(const vector<Edge>& edges, const Degrees& p) {
    unsigned word = 0;
    for (auto [a,b] : edges) word |= code[p[a]][p[b]];
    return word;
}

// Enumerate labelled graphs directly, adding edges unless they close a
// triangle. For each new representative mark its whole permutation orbit.
vector<unsigned> direct;
uint64_t labelled;
void graphs(unsigned i, unsigned word, Rows& row, vector<bool>& seen) {
    if (i==pairs.size()) {
        ++labelled;
        if (seen[word]) return;
        direct.push_back(word);
        auto edges=decode(word);
        Degrees p;
        iota(p.begin(),p.end(),0);
        do { seen[remap(edges,p)]=true; }
        while (next_permutation(p.begin(),p.begin()+h));
        return;
    }
    graphs(i+1,word,row,seen);
    auto [a,b]=pairs[i];
    if (!(row[a]&row[b])) {
        row[a] |= flag(b);
        row[b] |= flag(a);
        graphs(i+1,word|flag(i),row,seen);
        row[a] ^= flag(b);
        row[b] ^= flag(a);
    }
}

struct Table {
    Degrees degree{};
    // best(A,B) maximizes |M|+|I| over matchings with endpoints in A
    // and I contained in B and independent in the direct graph minus M.
    vector<int8_t> best;
    Table(unsigned word) : best(flag(2*h),-1) {
        auto edges=decode(word);
        for (auto [a,b] : edges) { ++degree[a]; ++degree[b]; }
        // Enumerate arbitrary edge subsets and keep the matchings.
        // For each one, mark all independent sets by their exact masks.
        for (unsigned m=0; m<flag(int(edges.size())); ++m) {
            unsigned endpoints=0;
            for (unsigned i=0; i<edges.size(); ++i)
                if (m&flag(i)) endpoints |= asMask(edges[i]);
            if (sizeOf(endpoints)!=2*sizeOf(m)) continue;
            for (unsigned I=0; I<=universe; ++I) {
                bool ok=true;
                for (unsigned i=0; i<edges.size(); ++i) {
                    if (m&flag(i)) continue;
                    if (!(asMask(edges[i])&~I)) { ok=false; break; }
                }
                if (ok) best[endpoints | (I<<h)]=int8_t(sizeOf(m)+sizeOf(I));
            }
        }
        // Maximize over both submasks in one subset transform.
        for (int i=0; i<2*h; ++i)
            for (unsigned s=0; s<best.size(); ++s)
                if (s&flag(i)) best[s]=max(best[s],best[s^flag(i)]);
    }
};
vector<Table> score;

uint64_t patterns, forests;
unsigned failures;

// Generate all four endpoint choices on each path independently of parity.
// Equal bits give odd paths. Opposite bits give even paths.
using Options=array<vector<unsigned>,32>;
void choices(const vector<Edge>& path, unsigned i, unsigned used, unsigned pay,
             unsigned odd, Options& options) {
    if (i==path.size()) {
        options[odd].push_back((universe^used) | ((universe^pay)<<h));
        return;
    }
    unsigned both=asMask(path[i]);
    for (unsigned selected=both; ; selected=(selected-1)&both) {
        if (!(used&selected))
            choices(path,i+1,used|selected,pay|(both^selected),
                    odd | ((selected==0 || selected==both) ? flag(i) : 0),
                    options);
        if (selected==0) break;
    }
}

void recordFailure(unsigned word, const vector<Edge>& path, unsigned odd) {
    ++failures;
    assert(h==8 && odd==0 && (path.size()==1 || path.size()==3));
    auto d=decode(word);
    // Independent description via a 5-cycle blowup. Delete the unique
    // vertex of degree two from the first exceptional link.
    int part[] = {1,1,4,4,2,2,0,3};
    unsigned model=0;
    for (auto [a,b] : pairs) {
        int delta=(part[b]-part[a]+5)%5;
        if (delta==1 || delta==4) model |= code[a][b];
    }
    auto bridges=code[2][3];
    if (path.size()==3) bridges |= code[0][1] | code[4][5];
    Degrees p;
    iota(p.begin(),p.end(),0);
    do {
        if (remap(d,p)==model && remap(path,p)==bridges) {
            cout << "  exception, " << path.size() << " even paths, image";
            for (int i:p) cout << " " << i;
            cout << "\n";
            return;
        }
    } while (next_permutation(p.begin(),p.end()));
    assert(false);
}

void testForest(const vector<Edge>& path) {
    // A graph is acyclic iff peeling leaves removes every edge.
    Degrees degree{};
    for (auto [a,b] : path) { ++degree[a]; ++degree[b]; }
    auto peel=degree;
    for (unsigned pass=0; pass<path.size(); ++pass) {
        auto edge=find_if(path.begin(),path.end(),[&](Edge e){
            auto [a,b]=e;
            return peel[a]*peel[b]>0 && (peel[a]==1 || peel[b]==1);
        });
        if (edge==path.end()) return;
        --peel[edge->first];
        --peel[edge->second];
    }
    ++forests;
    Options options;
    choices(path,0,0,0,0,options);
    int need=h-int(path.size());
    for (unsigned j=0; j<score.size(); ++j) {
        auto& t=score[j];
        bool ok=true;
        for (int v=0; v<h; ++v)
            if (t.degree[v]+degree[v]<3) { ok=false; break; }
        if (!ok) continue;
        for (unsigned odd=0; odd<flag(int(path.size())); ++odd) {
            ++patterns;
            auto& list=options[odd];
            if (none_of(list.begin(),list.end(),[&](unsigned s){
                    return t.best[s]>=need;
                }))
                recordFailure(direct[j],path,odd);
        }
    }
}
} // namespace

int main() {
    const uint64_t expected[] = {0,0,0,0,0,36,8845,778021,146547850};
    for (h=1; h<=8; ++h) {
        universe=flag(h)-1;
        labelled=patterns=forests=failures=0;
        pairs.clear();
        direct.clear();
        score.clear();
        for (int a=0; a<h; ++a)
            for (int b=a+1; b<h; ++b) {
                code[a][b]=code[b][a]=flag(int(pairs.size()));
                pairs.emplace_back(a,b);
            }
        {
            vector<bool> seen(flag(int(pairs.size())));
            Rows row{};
            graphs(0,0,row,seen);
        }
        for (auto word:direct) score.emplace_back(word);
        for (int r=0; r<=h-3; ++r) {
            vector<int> chosen(pairs.size());
            fill_n(chosen.begin(),r,1);
            do {
                vector<Edge> path;
                for (unsigned i=0; i<pairs.size(); ++i)
                    if (chosen[i]) path.push_back(pairs[i]);
                testForest(path);
            } while (prev_permutation(chosen.begin(),chosen.end()));
        }
        cout << "h=" << h << " labelled=" << labelled << " orbits=" << direct.size()
             << " forests=" << forests << " patterns=" << patterns
             << " failures=" << failures << endl;
        assert(patterns==expected[h]);
        assert(failures==(h==8 ? 2u : 0u));
    }
}
