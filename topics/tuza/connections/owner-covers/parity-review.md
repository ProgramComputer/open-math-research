# Independent review of even cuts on alternating four-cliques

26 December 2026 UTC. Agent-assisted open review by a separate reviewer who did not develop the argument. **Pass** for [Theorems 1 and 3, Corollary 2 and the supporting lemmas](parity.md). The result requires the stated coloring and contact load hypotheses. Proposition 6 ensures the rank tests with all blocks selected, so Theorem 3 gives the bound without the extra charge in that case. The general Tuza conjecture remains open. No Lean or Rocq verification.

## Structural checks

- Three pairwise adjacent contacts must share three distinct edges under the load bound. They force a four-clique with two disjoint red edges. Its faces exhaust the contact load on each edge. Deleting all block edges therefore leaves precisely the contacts of $K_0$. I rechecked [the repeated-tip argument](adaptive.md#4-conditional-degrees) there. A reversed test needs disjoint supporting sides, both red, so two reversals are impossible.
- Deleting domain columns restricts the row space to the complement. Rank preservation is injectivity of this restriction, equivalent by duality to surjectivity of the kernel projection onto the domain. This works for dependent rows too. Even row weights and the six endpoint tests on a block leave only the full parity relation possible. After fixing a base, every pair of distinct tips stays uniform. Two independent relations on at most four tips would add to one supported on at most two tips.
- I checked the one-block intersection cases, including two tips with one base vertex. For $c$ in the block the forced six blue edges make $abd$ all red. For $a$ in the block, $b$ has three neighbors there. The two-row sum leaves at least three vertices of each block. For three rows only a cycle of three distinct intersections can leave six vertices. A shorter exclusion works here. Any contact of $K_0$ among the six would use edges between different blocks. Each such edge forms an exterior triangle with the shared vertex of its two blocks, so every edge would be blue. For $s$ selected blocks in a pseudoforest, the induced incidence graph has at least $3s$ incident original vertices and at least $2s$ of them have degree one, even across disconnected components.

## Matching and costs

- Leaf deletion costs at most one and does not lower surviving weights. I compared the component bound with [Tutte–Berge, Theorem 2.1](https://math.mit.edu/~goemans/18433S13/matching-nonbip-notes.pdf#page=1). Degrees are measured before removing $U$. The internal weight bounds for odd orders $1,3,5,7,9$ are respectively $0,4/5,2,3,4$. The six-edge case on five vertices forces $K_{2,3}$, with weight $9/5$.
- I independently enumerated all nonempty uniform supports on up to four bits with fair single and pair projections. For zero through four bits the counts are $1,1,1,3,11$. Exact averaging across the allowed test identifications recovered every stated value in Lemma 5. Direct cover minimization over all 16 block assignments gave means $1/2$ for even parity and $3/4$ overall.
- The margins against [Heckman–Thomas, p. 1](https://thomas.math.gatech.edu/PAP/514.pdf#page=1) are $43/480,83/1680,1/1120$. Contracting the disjoint difficult blocks gives a tree. Its bridges consume at most two degree-two vertices per bridge, leaving at least four in total. Their margin exceeds $1/7$.
- Since each packed contact consumes two distinct blue edges, the expected cost bound is at most $7|B|/8$. The all-zero cut costs $|B|$, proving strictness for nonempty $B$. Restoring the deleted packing members bounds the surviving contact packing by $b$, and paying for their edges gives $2b-1+3m=2k+m-1$.

I also ran the [supplied check](parity-check.py) with Python 3 and assertions enabled. The command below reproduced the [log](parity-check.log) with no differences.

~~~sh
python3 -B parity-check.py | diff -u parity-check.log -
~~~
