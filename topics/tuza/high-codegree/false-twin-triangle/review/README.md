# Independent review of the degree-eleven false-twin lemma

**Verdict.** The computer-assisted structural lemma passes independent agent-assisted mathematical review. In a finite simple edge-minimal counterexample to Tuza’s inequality, assume each edge belongs to at most five triangles and at most five four-cliques. Two nonadjacent vertices with the same eleven neighbors cannot have a triangle in their common neighborhood such that each of its other eight vertices has exactly one neighbor on that triangle. The conclusion also applies to edge-minimal counterexamples within the degree-eleven, book-five class when the four-clique bound is supplied. The full book-five class and the four-independent-tip problem remain open. Lean and Rocq coverage is ⬜ None. [Tuza (1990)](https://doi.org/10.1007/BF01787705) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343)

**Ambient reduction.** I checked that Tuza’s publisher-hosted abstract compares the cardinality of an edge-disjoint triangle packing with the cardinality of an edge transversal. Delete the union of the edges of a nonempty packing of size $p$. Its triangles can be added to any packing of the smaller graph. If $X$ hits each triangle touching a deleted edge, it extends a transversal of the smaller graph. Hence $|X|\le 2p$ contradicts edge-minimality. Any edge belonging to just one triangle also reduces by packing that triangle and selecting its other two sides. Edges in zero triangles may be removed. Consequently every spoke at an apex has between two and five triangles, all visible because the neighborhood is exact. A packed link edge is always selected. An unselected packed spoke can only participate in a triangle with two vertices of that link.

**Adjacent rim vertices.** For adjacent link vertices $u,v$, the forced common neighbors are the two apices together with $D=N_L(u)\cap N_L(v)$. Every element of $D$ sees both apices, while the apices are nonadjacent. Four-cliques through $uv$ correspond bijectively to edges on the whole common neighborhood of $u,v$. The displayed vertices alone contribute $2|D|+|E(L[D])|$. Additional exterior vertices can increase the count. This makes the filter necessary in every extension. In the independent code, I built the entire 13-vertex graph and counted triangles and four-cliques directly on each edge by counting common neighbors and edges among them.

**Canonical labels.** The three group sizes sum to eight and are at most three because the center spokes have two triangles inside the distinguished triangle already. Hence the only size partition is $(3,3,2)$. Each graph on at most three vertices is specified up to isomorphism by its edge count. Sorting the two size-three counts and independently labeling the groups gives all twenty types. There are 21 independent cross-group pairs. For each type I generated each orbit by single transpositions and, when the within-group counts agree, an exchange of the two large groups and corresponding centers. For type 1 the sole nonidentity automorphism swaps the endpoints of its sole edge, and for type 2 it swaps the two leaves. Types 0 and 3 have full symmetric group. Every generated map preserves the distinguished triangle, all prescribed adjacencies and the certificate property, and the code checks that the orbit sizes sum to $2^{21}$ in each type.

**Matching and transversal checks.** A one-apex matched but unpaid spoke either has no neighbor outside the purchased vertices or sees only its partner there. In the latter case, an unpaid partner matched to it also has no other neighbor outside the purchased set. For two apices, the remaining exposed triangles at each apex correspond to the incident edges after all matched rims have been paid. Buying a vertex cover of those edges buys a spoke in each exposed triangle. The edge-disjointness of the rims is sufficient across the apices because they have distinct spokes.

I replayed the supplied program and wrote a separate C++20 census. It generates matchings by successive inclusion of available edges, then finds concrete vertex covers by branching between selecting a vertex and selecting all its neighbors. It reconstructs and checks an edge-disjoint triangle packing, a selected subset of actual edges and the factor-two budget for each successful representative. It tries single matchings directly, independently of the isolated-component optimization. The direct graph check examines every possible third vertex on each unpaid packed edge.

| Result | Orbits | Cross-edge words |
|---|---:|---:|
| All normalized encodings | 2,107,552 | 41,943,040 |
| Admissible | 245,516 | 5,128,781 |
| Single-apex certificate | 148,240 | 3,407,791 |
| Further two-apex certificate | 97,271 | 1,720,941 |
| Literal certificate | 5 | 49 |

The direct census agrees with each of the twenty supplied census rows in every column used in the proof. The portable replay also agrees with its archived output byte-for-byte. Independently, I transported the five residual packings to every one of their 49 labeled words. Each has twelve edge-disjoint triangles and 24 selected edges. For the literal checks I added one exterior vertex adjacent to every link vertex and to neither apex. Every possible ambient triangle containing an exterior vertex and a packed edge is represented by such a triangle, so this checks all possible exterior third vertices as well.

**Wing application.** In the designated raw triple the three centers and four tips each have exactly eleven forced neighbors. Each pair of centers already shares five neighbors, so the private groups for distinct centers cannot be identified in a book-five graph. The tip pairs $(3,4)$ and $(5,6)$ have the same respective neighborhoods, with the normalized internal types $001$ and $000$. The independent code checks the forced adjacencies. The first surviving link in the earlier log for each of these types normalizes to cross code 180917, and both graphs pass the double-matching check. The application only needs one such tip pair.

**Reproduction.** I used Apple Clang 21.0.0 and Python 3.13.5 on Darwin arm64. From the review directory, set `portable` to the directory containing the proposed certificate files and run the following commands. To check normalization of the two earlier links as well, supply the earlier single-tip census file `results.log` as a second argument to `literals.py`.

```sh
portable=..
python3 -B "$portable/check.py" > replay.txt
cmp replay.txt "$portable/replay.txt"
c++ -O3 -std=c++20 independent.cpp -o independent
./independent > independent.tsv 2> residual.txt
python3 -B compare.py . "$portable"
python3 -B literals.py "$portable/literals.jsonl"
./independent 0 0 0 180917
./independent 0 0 1 180917
```
