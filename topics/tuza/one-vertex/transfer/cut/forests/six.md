# Odd cycles obstruct Boolean switches with two owners per tip

Obstruction to the switch criterion in [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. [Independent review](review.md). No Lean or Rocq verification.

**Claim.** For each finite simple graph $`D`$ with $`n`$ vertices and $`m`$ edges, there is an instance of the [terminal argument](../../terminal.md) with $`2n`$ active heads and at most two owners at any tip. It satisfies the three packing equalities with $`q=6n+8m`$. An admissible switch set as in [Proposition 1](../../potential.md) exists exactly when $`D`$ is bipartite. In particular a triangle gives a six-row obstruction. This disproves universal feasibility of those switches, leaving the matching transfer open. All these graphs have a cover of cost $`q+3n+2m`$.

The idea is to make each row consist of a required-to-optional implication followed by several optional-to-forbidden implications. Pair the first steps between two copies of each vertex. Pair the last steps along edges in each copy. One must select at least one copy of each vertex, but adjacent vertices cannot select the same copy.

## Construction

Use two disjoint copies of $`D`$ as a graph on row indices. Denote adjacency within a copy by $`i\sim k`$ and the other copy of $`i`$ by $`\bar i`$. Write $`d_i`$ for the degree of $`i`$. Introduce the heads $`a_i,b_i,h_i`$ for each row index. All other vertices except the later added $`x`$ are exterior. Write $`T_i=T_{\bar i}`$ and $`W_{ik}=W_{ki}`$. The vertices $`V_{ik}`$ are indexed by ordered adjacent pairs, with no identifications. All remaining names are distinct.

For each row include all edges of these packed triangles, called owners.

$$
a_i b_{\bar i} R_i,\qquad a_i h_i S_i,\qquad a_i b_i T_i.
$$

For each ordered pair $`i\sim k`$ include the edges of two further owners.

$$
a_i b_k W_{ik},\qquad a_{\bar i} b_k V_{ik}.
$$

Add the edges $`R_iS_i`$ and $`a_i V_{ik}`$ for the corresponding indices. Finally for each distinct tip $`Y`$ of type $`T`$ or $`W`$ use a fresh exterior vertex $`Z_Y`$, add $`YZ_Y`$ to the matching $`M`$, and join $`Z_Y`$ to the two column heads of the owners at $`Y`$. These are all edges of $`F`$, including $`M`$. Let $`U`$ be the set of heads. Put $`K=(F-M)+xU`$ and $`G=F+xU`$.

The bases in row $`i`$ use $`h_i,b_{\bar i},b_i`$, the columns of the neighbors of $`i`$ and the columns of the neighbors of $`\bar i`$. These lists are disjoint since $`D`$ is simple and the copies are disjoint. At each shared tip the two owners use distinct rows and columns. The indicated owners are therefore edge-disjoint and give $`3+2d_i`$ triangles in each row, hence $`q`$ overall. The head graph is bipartite with the $`a_i`$ on one side. The only ordinary contacts are $`a_iR_iS_i`$, so exactly those row heads are active.

## Ranks

In $`F`$ each pair $`R_i,S_i`$ supports at most two triangles in a packing, since the contact conflicts with both owners. Each $`Y,Z_Y`$ supports at most two, since every triangle there uses one of the two column legs at $`Y`$. Each $`V_{ik}`$ supports at most one, since both possibilities use $`b_k V_{ik}`$. These groups exhaust the triangles and their bounds sum to $`q`$. Thus $`\nu(F)=\nu(F-M)=q`$.

There is no way to evade this example by taking another maximum packing of $`F-M`$. Equality forces both ordinary owners at $`R_i,S_i`$ for every $`i`$, hence no ordinary contacts. Every base must occur since there are $`q`$ bases. Each $`a_{\bar i} b_k`$ with $`k\sim i`$ can only use $`V_{ik}`$. Thus $`a_i b_k`$ cannot use $`V_{ik}`$ and must use $`W_{ik}`$. These choices force every $`a_i b_i`$ at $`T_i`$. The displayed packing is unique.

In $`K`$ every triangle has a unique row. A row $`i`$ exceeding its $`3+2d_i`$ owners in a packing must take its contact and all its bases. Put $`j=\bar i`$ and $`d=d_i=d_j`$. The contact forces $`xa_i h_i`$ and $`a_i b_j T_i`$. In particular the row can no longer use $`x`$. The bases $`a_i b_k`$ for $`k\sim j`$ must all use their native tips $`V_{jk}`$, since no other old page exists on any of these bases. The base $`a_i b_i`$ cannot use $`T_i`$, so it must use some $`W_{i\ell}`$ with $`\ell\sim i`$. Thus $`d>0`$. This displaces the native $`a_i b_\ell W_{i\ell}`$, and the base $`a_i b_\ell`$ must use $`V_{i\ell}`$.

Now consider row $`j`$. Exclude temporarily the contact and the two bases $`a_j h_j,a_j b_i`$. The remaining bases can use only the following places.

* The $`d`$ tips $`W_{jk}`$ with $`k\sim j`$.
* The $`d-1`$ tips $`V_{ik}`$ with $`k\sim i`$ and $`k\ne\ell`$.
* The vertex $`x`$.

Indeed $`b_j T_i`$ is occupied, as are all $`b_k V_{jk}`$ with $`k\sim j`$ and $`b_\ell V_{i\ell}`$. Each listed place supports at most one triangle of row $`j`$. Thus there are at most $`2d`$ triangles before restoring the three excluded possibilities. If all three are taken then the contact forces $`xa_j h_j`$, reducing the previous bound by one. In all cases row $`j`$ contributes at most $`2d+2`$, one less than its owner count. Pairing each excessive row with its partner proves $`\nu(K)=q`$.

## Switches

The required bases are $`a_i b_{\bar i},a_i h_i`$. The forbidden bases are exactly $`a_i b_k`$ with $`k\sim i`$, witnessed by the free legs $`a_iV_{ik}`$. The only optional bases in any cycle are $`a_i b_i`$. Denote their switch indicators by $`s_i`$.

At $`T_i`$ both crosses are required, giving $`s_i\lor s_{\bar i}`$. At $`W_{ik}`$ both natives are forbidden, giving $`\neg s_i\lor\neg s_k`$. All these tips have contacts on $`M`$ at both column legs. Thus each surviving cycle is reachable even if the test is restricted to cycles starting at mates blocked by such contacts. No other cycles are possible.

A successful assignment selects at least one copy of each vertex, and no two adjacent vertices select the same copy. Choosing any selected copy of each vertex gives a proper two-coloring of $`D`$. Conversely a proper two-coloring gives a successful assignment by selecting just the prescribed copies. For an odd cycle this is impossible. Nevertheless all bases and all exterior edges cover $`G`$, using $`q+2n+n+2m`$ edges, less than $`2q`$ when $`n>0`$.

For $`D`$ an odd cycle, the clauses are inclusion-minimal unsatisfiable. Removing the clause at a $`T`$ permits selecting neither copy of that vertex and alternating around the remaining path. Removing a clause at a $`W`$ permits giving both endpoints of its underlying edge the copy of that clause and alternating along the remaining even-length path.

The [five-cycle extension](amplification.md) keeps the same clauses and makes the cost of requiring every base exceed twice the common packing rank by an arbitrarily large amount.

## Exact check for a triangle

Using Python 3.10 or later with assertions enabled, run the following from this directory.

```sh
python3 -B six.py | diff -u six.txt -
```

Expect no differences. The [checker](six.py) reconstructs every triangle from the edge set and calculates the local packing bounds in $`F`$. In $`K`$ it enumerates every packing in each row and checks all 3,312 combinations of partner-row packings exceeding 14 triangles. Every such combination shares an edge. It derives the signs and tests all 64 choices of relevant optional bases against the nine clauses. The [output](six.txt) records the counts. The common packing rank is 42 and the explicit cover costs 57. The general argument above uses no enumeration.
