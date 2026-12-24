// Exact cost with prescribed core occupation and purchases, by fixing the
// purchased spokes first. The same calculation tests a stand-alone reduction.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <functional>
#include <iostream>
#include <set>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error Assertions are required.
#endif

using namespace std;
using Mask = unsigned;
using Graph = array<Mask, 11>;
using SlotMap = array<int, 7>;
using State = pair<Mask, Mask>;

constexpr Mask bit(int i) { return 1u << i; }
int take(Mask &s) {
  assert(s);
  int i = countr_zero(s);
  s &= s - 1;
  return i;
}
void toggle(Graph &g, int i, int j) {
  g[i] ^= bit(j);
  g[j] ^= bit(i);
}
int edges(const Graph &g, Mask s) {
  int e = 0;
  while (s) {
    int v = take(s);
    e += popcount(g[v] & s);
  }
  return e;
}

bool admissible(const Graph &g) {
  for (int v = 0; v < 11; ++v) {
    int d = popcount(g[v]);
    if (d == 1 || d > 5 || edges(g, g[v]) > 5)
      return false;
    int four = 0; // triangles inside the neighbors of v
    for (Mask ns = g[v]; ns;) {
      int w = take(ns);
      Mask common = g[w] & g[v];
      int a = popcount(common);
      if (a > 3 || a + edges(g, common) > 5)
        return false;
      four += edges(g, ns & g[w]);
    }
    if (four > 1)
      return false;
  }
  return true;
}

struct Search {
  // A branch that buys more spokes than the matching can pay for
  // cannot improve the incumbent. List submasks in order of cardinality.
  array<vector<Mask>, 2048> subsets;
  Search() {
    for (Mask s = 0; s < bit(11); ++s) {
      for (Mask t = s;; t = (t - 1) & s) {
        subsets[s].push_back(t);
        if (!t)
          break;
      }
      sort(subsets[s].begin(), subsets[s].end(),
           [](Mask a, Mask b) { return popcount(a) < popcount(b); });
    }
  }

  Graph g;         // all rims left to cover
  Graph available; // rims eligible for either packing move
  Mask live;
  vector<array<int, 3>> triangles;
  array<signed char, 2048> memo;

  int matching(Mask s) {
    if (memo[s] >= 0)
      return memo[s];
    Mask rest = s;
    int v = take(rest);
    int a = matching(rest);
    for (Mask ns = available[v] & rest; ns;) {
      int w = take(ns);
      a = max(a, 1 + matching(rest ^ bit(w)));
    }
    return memo[s] = a;
  }

  // The remaining packed rims must be a matching. Off the bought set,
  // its endpoints can only be isolates or whole K2 components.
  int completion(Mask occ, Mask bought) {
    int count = 0;
    Mask free = bought & ~occ;
    Mask outside = live & ~bought;
    for (Mask ns = outside; ns;) {
      int v = take(ns);
      Mask n = g[v] & outside;
      if (!n) {
        free |= bit(v) & ~occ;
        continue;
      }
      if (occ & bit(v))
        return -1;
      if (has_single_bit(n) && (n & ns & available[v]) &&
          (g[countr_zero(n)] & outside) == bit(v))
        ++count;
    }
    return count + matching(free);
  }

  // Enumerate edge-disjoint sets of triangles in the eligible rim graph.
  // Keep the best charge for each input. In a stand-alone search we can
  // return immediately after the first nonpositive nonempty reduction.
  template <bool alone>
  void recurse(const vector<State> &states, vector<int> &best, int start,
               int nt) {
    memo.fill(-1);
    memo[0] = 0;
    bool descend = false;
    for (int j = 0; j < int(states.size()); ++j) {
      auto [o, f] = states[j];
      // Even after more triangles the matching cannot exceed this bound.
      int cap = popcount(live & ~o) / 2;
      if (nt - cap >= best[j])
        continue;
      for (Mask extra : subsets[live & ~f]) {
        int paid = nt + popcount(extra);
        if (paid - cap >= best[j])
          break;
        int add = completion(o, f | extra);
        if (add >= 0 && (!alone || nt + add > 0))
          best[j] = min(best[j], paid - add);
        if (alone && best[j] <= 0)
          return;
      }
      if (nt + 1 - cap < best[j])
        descend = true;
    }
    if (!descend)
      return;
    for (int k = start; k < int(triangles.size()); ++k) {
      auto [a, b, c] = triangles[k];
      if (!(available[a] & bit(b)) || !(available[a] & bit(c)) ||
          !(available[b] & bit(c)))
        continue;
      auto flip = [&] {
        for (Graph *h : {&g, &available}) {
          toggle(*h, a, b);
          toggle(*h, a, c);
          toggle(*h, b, c);
        }
      };
      flip();
      recurse<alone>(states, best, k + 1, nt + 1);
      flip();
      if (alone && best[0] <= 0)
        return;
    }
  }

  template <bool alone>
  vector<int> solve(Graph all, const Graph &forbid,
                    const vector<State> &states) {
    g = all;
    live = 0;
    triangles.clear();
    for (int i = 0; i < 11; ++i) {
      available[i] = g[i] & ~forbid[i];
      if (g[i])
        live |= bit(i);
    }
    for (int a = 0; a < 11; ++a)
      for (int b = 0; b < a; ++b)
        if (available[a] & bit(b))
          for (int c = 0; c < b; ++c)
            if (available[a] & available[b] & bit(c))
              triangles.push_back({a, b, c});
    // Isolated contacts matter when spokes are already occupied or paid.
    for (auto [o, f] : states)
      live |= o | f;
    vector<int> best(states.size(), alone ? 1 : 100);
    recurse<alone>(states, best, 0, 0);
    return best;
  }
};

int main() {
  SlotMap contacts;
  for (auto &x : contacts)
    cin >> x;
  int n, k;
  cin >> n >> k;
  assert(cin && n > 0 && k > 0);
  vector<SlotMap> perms(n);
  for (auto &p : perms)
    for (auto &x : p)
      cin >> x;
  vector<State> states(k);
  for (auto &[o, f] : states)
    cin >> o >> f;
  int nf;
  cin >> nf;
  vector<vector<int>> groups(nf);
  for (auto &row : groups) {
    int m;
    cin >> m;
    row.resize(m);
    for (int &j : row) {
      cin >> j;
      assert(0 <= j && j < k);
    }
  }
  assert(cin);

  Graph fixed{}, forbid{};
  Mask edge[7][7]{};
  for (int v = 7; v < 11; ++v)
    for (int u = 7; u < v; ++u)
      toggle(fixed, u, v);
  for (int v = 0, r = 0; v < 7; ++v) {
    for (int u = 7; u < 11; ++u)
      if (contacts[v] & bit(u - 7))
        toggle(fixed, v, u);
    for (int u = 0; u < v; ++u) {
      edge[v][u] = edge[u][v] = bit(r++);
      if (contacts[v] & contacts[u])
        toggle(forbid, u, v);
    }
  }
  // For every relabeling p of a representative, pull the requested
  // states back to the representative. No averaging over labelings.
  vector<State> queries;
  vector<vector<int>> index;
  for (auto p : perms) {
    auto pull = [&](Mask s) {
      Mask t = 0;
      for (int v = 0; v < 7; ++v)
        if (s & bit(p[v]))
          t |= bit(v);
      return t;
    };
    auto &row = index.emplace_back();
    for (auto [o, f] : states) {
      State q{pull(o), pull(f)};
      auto it = find(queries.begin(), queries.end(), q);
      row.push_back(int(it - queries.begin()));
      if (it == queries.end())
        queries.push_back(q);
    }
  }
  vector<bool> seen(bit(21));
  int total = 0, eligible = 0, reduced = 0, retained = 0;
  set<vector<int>> out;
  Search search;
  for (Mask m = 0; m < bit(21); ++m) {
    if (seen[m])
      continue;
    Graph rim{}, link = fixed;
    for (int i = 0; i < 7; ++i)
      for (int j = 0; j < i; ++j)
        if (m & edge[i][j]) {
          toggle(rim, i, j);
          toggle(link, i, j);
        }
    int size = 0;
    for (auto p : perms) {
      Mask image = 0;
      for (int i = 0; i < 7; ++i)
        for (Mask ns = rim[i] & (bit(i) - 1); ns;) {
          int j = take(ns);
          image |= edge[p[i]][p[j]];
        }
      if (!seen[image]) {
        seen[image] = true;
        ++size;
      }
    }
    assert(seen[m]);
    total += size;
    if (!admissible(link))
      continue;
    eligible += size;
    if (search.solve<true>(link, {}, {{0, 0}})[0] <= 0) {
      reduced += size;
      continue;
    }
    retained += size;
    auto costs = search.solve<false>(rim, forbid, queries);
    for (const auto &target : index) {
      vector<int> v;
      for (int j : target) {
        assert(costs[j] >= -3 &&
               costs[j] <= popcount(queries[j].first & ~queries[j].second));
        v.push_back(costs[j]);
      }
      out.insert(v);
    }
  }
  cout << total << ' ' << eligible << ' ' << reduced << ' ' << retained << '\n';
  // Project to each center's actual template coordinates before
  // dominance comparisons. A dominating row comes earlier in reverse
  // lexicographic order.
  for (const auto &group : groups) {
    set<vector<int>, greater<vector<int>>> projected;
    vector<int> row(group.size());
    for (const auto &prices : out) {
      for (int i = 0; i < int(group.size()); ++i)
        row[i] = prices[group[i]];
      projected.insert(row);
    }
    vector<vector<int>> frontier;
    for (const auto &v : projected) {
      auto dominates = [&](const vector<int> &w) {
        for (int i = 0; i < int(v.size()); ++i)
          if (w[i] < v[i])
            return false;
        return true;
      };
      if (none_of(frontier.begin(), frontier.end(), dominates))
        frontier.push_back(v);
    }
    cout << frontier.size() << '\n';
    for (const auto &v : frontier) {
      for (int x : v)
        cout << x << ' ';
      cout << '\n';
    }
  }
}
