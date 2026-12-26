# Independent review of Magicalliuning’s rooted packing criterion

26 December 2026. Agent-assisted mathematical review for [Tuza issue #343](https://github.com/ProgramComputer/open-math-research/issues/343).

**Verdict.** I found no gap in Theorem 1, Lemma 2, the residual and rigidity assertions of Section 4, Theorem 3 or the orientation argument following it. The criterion proves Tuza’s inequality for graphs admitting a nonempty maximum packing with a common reachable member. The general conjecture remains open. The graph arguments are written proofs. The supplied Lean file concerns ten local lemmas. Source inspection and the [Linux replay](https://github.com/ProgramComputer/open-math-research/actions/runs/51926579231) passed.

I reviewed [Magicalliuning, *Rooted triangle packings, induced trees and an obstruction at two distinct edges*](https://gist.github.com/Magicalliuning/f869b3dcec423417e1a25ca7a3330675/1bf2df1bfe0d29d3dcf78bb575e9a44777417e8c#file-proof-md), revision `1bf2df1bfe0d29d3dcf78bb575e9a44777417e8c` of 12 December 2026. The author credits OpenAI Codex. This review checks the argument in that revision independently of its Lean file. It makes no priority claim.

## Comparison with the question

In the abstract of [Zsolt Tuza, *A conjecture on triangles of graphs*, Graphs and Combinatorics 6 (1990), 373–380](https://doi.org/10.1007/BF01787705), the hypothesis bounds the number of pairwise edge-disjoint triangles by $k$. The proposed conclusion bounds the size of an edge set meeting every triangle by $2k$. I checked the publisher’s abstract from a saved copy of its article page. A fresh request returned HTTP 503. The bibliography credits Tuza’s contribution to *Finite and Infinite Sets* from the 1981 Eger meeting, p. 888. I did not inspect that earlier page.

For a finite simple graph $G$, let $\nu(G)$ be the maximum packing size and $\tau(G)$ the minimum cover size. Taking $k=\nu(G)$ gives the usual conjecture. Conversely, if $\tau(G)\le 2\nu(G)$ then every upper bound $k$ on the packing size gives the requested cover bound. Two distinct three-cliques share an edge precisely when they share two vertices. An edge cover of the triangles is precisely a set of graph edges whose deletion destroys every triangle. These definitions also match the [statement linked through the note, lines 38–79](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/TuzaConjecture.lean#L38-L79). I used that file only to compare definitions.

## Why one root suffices

An edge is thin when it belongs to exactly two triangles of **the original graph**. It is heavy when it belongs to at least three. For a packing $P$, put $A\to B$ between distinct members if some triangle outside $P$ meets $A$ in a thin edge and meets $B$ in any edge. A path of length zero is allowed. A common root is a member reachable from every member. Reversing the arcs would change the hypothesis.

### Lifting from a subpacking

Fix $D\in P$, let $Q$ consist of all members that reach $D$, and put $q=|Q|$. Write $E(Q)$ for the union of their edge sets. For each member except $D$ in $Q$, omit the thin edge realizing a first step of a shortest path to $D$. Let $X$ be the set of omitted edges and $L=E(Q)\setminus X$. Edge-disjointness gives $|X|=q-1$ and $|L|=2q+1$.

Every triangle touching $E(Q)$ meets $L$. Each packed triangle in $Q$ keeps at least two edges. For any other triangle $R$ touching $E(Q)$, consider a member of $Q$ touching $R$ at minimum distance to $D$. If it omits this contact, thinness forces $R$ to be the very triangle witnessing its chosen step. The next member also touches $R$ and has smaller distance. This contradiction proves the lift even when several omitted contacts use the same witness. Hence every cover $C$ of $H=G-E(Q)$ gives a cover $F=L\cup C$ of $G$. This step works for arbitrary $P$.

### Saving one edge or finding two witnesses

Now assume $P$ is **maximum**. For $e\in L$, let $W(e)$ contain the triangles whose sole edge in $F$ is $e$. An empty family permits deletion of $e$. Suppose neither a deletion nor an exchange of two retained edges for one graph edge saves an edge.

Call $e$ dirty if some member of $W(e)$ uses an omitted edge. Charge $e$ to one such omission. The omitted edge lies on its owner and just one other triangle. Its owner has at least two hits, and the other triangle can have only one sole hit. Thus the charges are injective. At least $q+2$ retained edges are clean. Every witness at a clean edge $e$ meets $E(Q)$ only at $e$.

On an owner $abc\in Q$, suppose two clean edges $ab,ac$ have no witness touching $E(P\setminus Q)$. Each has a witness, say $abx$ and $acy$. All their edges apart from the displayed bases avoid $E(P)$. The tips are outside $abc$. Different tips would give two edge-disjoint triangles replacing one, contradicting the maximum size of $P$. This holds for every pair of witnesses, so all use the same tip $x$. The triangle $bcx$ exists and its two edges at $x$ avoid $E(P)$. The lift by $L$ alone therefore forces $bc\in L$. Replacing $ab,ac$ by $ax$ hits all former sole-hit witnesses. The only triangle containing both removed edges is $abc$, still hit at $bc$. This contradicts the assumption against a saving.

At most one clean edge per owner can lack a witness meeting $E(P\setminus Q)$. Consequently at least two distinct clean edges have witnesses meeting $E(P\setminus Q)$. Each such outside contact belongs to its packed owner and its witness. If thin, it gives an arc from outside $Q$ into $Q$, contradicting the definition of $Q$. Thus every such contact is heavy. Both edges of the witness other than its sole hit avoid $C$.

This proves Lemma 2 for **any** residual cover. If $Q=P$, maximality makes $H$ triangle-free, so take $C=\varnothing$. No outside contact exists. The initial $2\nu(G)+1$ edges therefore admit the claimed saving. An exchanged edge may lie outside the packing. The empty maximum packing case has no triangles.

The maximum-size requirement enters in the two-witness exchange. For example, attach a new triangle with a separate fresh vertex to each edge of one triangle. The original triangle alone is a rooted maximal packing. The three attached triangles are edge-disjoint, so a cover of size two is impossible. This illustrates why maximality alone cannot justify the saving.

## What a minimal counterexample would force

Assume $G$ violates the conjecture and every graph obtained by deleting a nonempty set of edges satisfies it. Set $k=\nu(G)$. Paying for one deleted edge gives $\tau(G)\le 2k+1$, hence equality by integrality. No edge can belong to zero triangles. If an edge belongs only to $T$, delete **all three edges** of $T$. A residual packing extends by $T$ and a residual cover extends by the other two edges of $T$. This would prove the desired bound. Every edge is therefore thin or heavy.

For any nonempty packing and any root, the lift above and residual minimality give

$$
2k+1\le\tau(H)+2q+1\le 2\nu(H)+2q+1\le 2k+1.
$$

The last inequality follows by adjoining $Q$ to a largest packing in $H$. Thus $\nu(H)=k-q$ and $\tau(H)=2(k-q)$. Every maximum packing of $H$ extends by $Q$. Every minimum cover of $H$ lifts to a minimum cover for every choice of omitted contacts. An internally rooted subpacking can be used as the entire initial packing in this calculation.

For the rigidity identity, consider each outside triangle $R$ with at least one thin contact in $Q$. Write $a_R,b_R$ for its numbers of thin and heavy contacts in $Q$. A retained thin edge can be essential only on its unique outside triangle, since its owner retains another edge. Every heavy contact is retained. When $b_R\ge 1$, no thin contact of $R$ can be retained. When $b_R=0$, the lift forces at least one, and essentiality forces exactly one. In the latter case every minimum residual cover avoids the remaining edges of $R$ in $H$. Each omission is counted once, giving

$$
\sum_R \left(a_R-\mathbf{1}_{b_R=0}\right)=q-1.
$$

**Quantifiers for subsequent exchanges.** When $P$ is maximum, the particular packing $P\setminus Q$ is maximum in $H$. For every minimum $C$ and every allowed $X$, the first alternative in Lemma 2 is impossible. Its two clean edges and their witnesses may depend on both choices. Distinct witnesses need not give distinct outside packed owners. The heavy-contact conclusion uses that $Q$ contains every predecessor in the chosen $P$. An internally rooted subpacking alone need not have this property in a larger packing. Also, the sets of predecessors of different roots may overlap. The lift does not authorize adding their costs or choosing their omissions independently.

## Induced trees and the directed components

Let $J$ join distinct triangles sharing an edge. Let $D_2$ keep only the adjacencies through thin edges. A cycle in $D_2$ or an extra adjacency in $J$ within a component gives a simple path $T_0,\ldots,T_d$ in $D_2$ with $d\ge 2$ and adjacent endpoints in $J$. Minimize length over **such paths**, excluding length one even when the endpoints themselves are adjacent in $D_2$. Any further nonconsecutive intersection would give a shorter qualifying subpath. Consecutive contacts along the path are distinct, since a thin edge cannot lie on three triangles.

* If $d=2t$, the $t$ odd-indexed triangles form a packing. Buy each of their off-path edges, one path contact at each of the $t-1$ interior even vertices and the common edge of the endpoints. The cost is at most $2t$. The common edge may be outside the packing, which is allowed.
* If $d=2t-1$, pack the $t$ even-indexed triangles. Buy both edges other than the forward contact on each. Each interior odd-indexed triangle is hit from its successor. The last triangle shares an edge with $T_0$ different from the omitted forward contact, since that contact belongs only to $T_0,T_1$ and $d\ge3$.

Every omitted packed edge in either case is thin, and its unique other triangle has been hit. The graph remaining after deletion of the packed edges admits a cover of size at most $2(k-t)$ by minimality and packing extension. Adding that cover contradicts the failure of the conjecture, even if some purchases coincide. Thus $D_2$ is a forest whose components are induced in $J$.

A component of order $n$ has $2(n-1)$ thin incidences. The other $3n-2(n-1)=n+2$ incidences use distinct heavy edges. Otherwise two triangles in the component would have a further adjacency or share two edges, both impossible. Either nonempty side of a connected subtree is a packing. The intermediate triangles between successive members on an even-length tree path give arcs in both directions. Hence this side is internally rooted and has the stated simultaneous extension and lifting properties.

For the orientation restriction, use the bipartite subgraph of $D_2$ between $P$ and the outside triangles having a thin contact in $P$. Retain isolated members of $P$. Contract its trees. From each outside triangle draw a transition to each packed member meeting it in a heavy edge, using their contracted vertices. A loop would contradict inducedness. A simple directed cycle would give one incoming packed vertex and one outgoing outside vertex in each visited tree. Join these by the unique thin path. The resulting alternating cycle has distinct vertices because the trees are disjoint and visited once. Pack its left vertices. Omit each forward thin contact and retain the other two edges per member. Every omitted edge’s unique outside triangle is hit by the next packed member on another edge. At that member the incoming and outgoing contacts differ, since the outgoing one is thin and the adjacent outside triangles are distinct. This again yields a forbidden cover at cost $2t$ for $t$ packed members.

The contracted graph is therefore acyclic. Each thin tree connects its packed members in both directions. Every packing arc between two trees uses an outside triangle on the source side and a heavy contact at the destination. Hence the sets of packed members in these trees are exactly the strongly connected components. For a nonempty maximum packing, a unique sink would give a common reachable member. At least two sinks are necessary for a violation. These conclusions do not assert that a violation with several sinks exists.

The examples in Section 6 also check out. Adding a fresh degree-two vertex on a chosen edge creates one triangle. The original four-clique contributes at most one packed face, and each successive pair of attached triangles contributes at most one. The displayed packing attains this bound and has arcs toward the original face. In $K_5$ every edge is heavy. Removing one edge leaves odd degrees at its endpoints, so nine edges cannot be partitioned into three triangles. Two triangles meeting at one vertex give a maximum packing. Partition the vertices into parts of sizes two and three. The four internal edges meet every triangle. This graph satisfies Tuza’s bound without a rooted maximum packing.

## Independent finite check

Run `python3 -B check_examples.py` with Python 3.10 or newer and assertions enabled. The [standard-library script](check_examples.py) partitions the $2^{15}$ six-vertex graphs by all vertex permutations. Smaller examples occur after adding isolated vertices. It enumerates packings, roots and distinct omission sets from shortest first steps. For maximum packings it tries every cover of the residual graph, including nonminimum covers. It tests deletions and exchanges directly before seeking the two witnesses. For the path and cycle constructions it checks the cost and all triangles touching the packed edges, without assuming the existence of a minimal counterexample.

The run on 26 December passed on all 156 representatives. It checked 2,656 lifts and 253,672 combinations of a maximum packing, root, omission set and residual cover. In 203,898 combinations a deletion worked. In another 42,676 an exchange worked. The remaining 7,098 had the required witnesses. All 470 rooted maximum cases with empty residual cover admitted a saving. The local reductions passed for 250 even-path choices, 77 odd paths and 170 alternating cycles with at least one heavy transition, counting cycles within their respective packings. These finite checks supplement the general arguments above.

## Formal scope and reproduction

The [pinned Lean file](https://gist.github.com/Magicalliuning/f869b3dcec423417e1a25ca7a3330675/1bf2df1bfe0d29d3dcf78bb575e9a44777417e8c#file-root-lean) imports only `Mathlib.Tactic`. I inspected the ten declarations in namespace `RootedPacking` and the [author’s verification script](https://gist.github.com/Magicalliuning/f869b3dcec423417e1a25ca7a3330675/1bf2df1bfe0d29d3dcf78bb575e9a44777417e8c#file-verify-sh). I found no proof placeholder, new axiom, native decision procedure, custom elaborator or command executing external code in the Lean source. The shell script works in a temporary subdirectory, calls Lean, filters its axiom output and lists source hashes. It assumes an existing Mathlib environment and prints the compiler version without enforcing it.

| Lean declarations | Scope |
|---|---|
| `survive`, `no_entry` | A descending choice in a nonempty finite set of contacts and a consequence of closure under predecessors. The graph hypotheses are inputs. |
| `dirty_bound`, `two_exits` | An injective charge bound and a counting argument assuming uniqueness per owner. The private-witness geometry supplies uniqueness on paper. |
| `replace_two` | The cardinality saving and cover conclusion assuming every affected row has a surviving hit or contains the new edge. |
| `residual`, `cyclic_reduction` | Natural-number consequences of the assumed packing, residual and lift inequalities. |
| `side_counts`, `even_path`, `distinct_ports` | Arithmetic identities for a side of a tree, the path cost and the number of remaining incidences. |

None of these declarations states a graph theorem. The construction of the contacts, the packing exchanges, the graph interpretation of the counting hypotheses, and the assembly of the conclusions remain outside Lean. No Rocq source accompanies the revision.

The author specifies Linux and Lean 4.33.1 but supplies no Mathlib revision or Lake manifest. For reproducibility this audit chooses [Mathlib v4.33.1](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) at `0df444a360eaa60ab8c11dca51a86af692955474`, with its [dependency manifest](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/lake-manifest.json). Its toolchain matches [Lean v4.33.1](https://github.com/leanprover/lean4/releases/tag/v4.33.1), commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The author’s precise Mathlib checkout is unknown.

1. From this directory, use Bash, curl and Python 3 to run `bash check.sh --source-only`. The [audit script](check.sh) fetches the exact revision and checks three SHA-256 digests before inspecting the source. It checks the import, theorem names, axiom queries and shell syntax. This step passed on 26 December.
2. For the full replay, use an isolated x86-64 Linux runner with the preceding tools, Git, a C toolchain, tar, zstd, GNU coreutils, network access and space for the Lean release and Mathlib cache. Run `bash check.sh`. The script verifies the compiler archive, Mathlib commit and dependency pins. It requests `lake exe cache get Mathlib.Tactic` and runs the author’s unchanged `bash verify.sh --local-only` in the Lake environment.
3. Inspect the ten theorem types and axiom reports printed after importing the compiled module. The author’s gate accepts only axiom-free proofs or subsets of `propext`, `Classical.choice` and `Quot.sound`. A successful run should print `PASS 10 local Lean lemmas` and exit successfully after the import and dependency checks. This would establish only the local formal scope shown above.

## Linux outcome

The [26 December run](https://github.com/ProgramComputer/open-math-research/actions/runs/51926579231/job/160545820536) checked all pinned hashes, the ten local lemmas, the imported theorem types and the dependency commits. The axiom report from the compiled module agreed with the source build.

- `RootedPacking.no_entry` used no axioms.
- `cyclic_reduction`, `side_counts`, `even_path` and `distinct_ports` used `propext` and `Quot.sound`.
- `survive`, `dirty_bound`, `two_exits`, `replace_two` and `residual` used `propext`, `Classical.choice` and `Quot.sound`.

These are the ten local declarations listed above. The graph-level result rests on the written argument.
