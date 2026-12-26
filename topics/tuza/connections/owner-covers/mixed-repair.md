# Adaptive repairs alongside type 3 purchases

Proposed extension of [the adaptive matching estimate](adaptive.md) for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). 26 December 2026 UTC. No Lean or Rocq verification.

## 1. Which contacts need to be included?

In a graph colored blue and red, call a triangle with exactly two blue edges a contact. Give vertices independent fair bits. A contact requires repair if its two blue edges cross. An edge repair buys one edge of the graph, and can serve several contacts.

**Lemma 1.** Suppose no triangle has exactly one blue edge. For any chosen subfamily $\mathcal A$ of contacts whose edge-intersection graph $K$ is triangle-free, the expected cost of repairing all its missed contacts is at most

$$
\frac12 W(K),\qquad W(K)=\frac{n}2-
\frac14\sum_{uv\in E(K)}L(d_u,d_v,c_{uv}).
$$

Here $n$ is the number of contacts in $\mathcal A$, $d_u$ is degree in $K$, and $L$ is the blue or red entry for the shared edge color $c_{uv}$ in [the conditional table](adaptive.md#4-conditional-degrees). This gives $W(K)<\alpha(K)$ if $K$ has at least one vertex and $W(K)=0$ otherwise. All-red triangles may occur. Contacts outside $\mathcal A$ need not be repaired in this estimate.

**Proof.** Use the matching of missed contacts, restricted to $\mathcal A$. The only step of the [matching proof](adaptive.md) requiring care after dropping contacts is Lemma 4 about a shared tip. We supply the revised argument.

Let the adjacent contacts be $abc,abd$, missed with the vertex bits on $a,b,c,d$ fixed. When a tip $x$ appears at two sides meeting the same vertex $p$, both neighboring contacts require the same relation of bits on $px$. Otherwise the two sides may be taken as $ac,bd$. The two additional contacts are then $acx,bdx$.

* If $ab$ is red, the bits of $a,b$ agree. Edges $ax,bx$ have the same color, since $abx$ cannot have exactly one blue edge. Thus both tests on $x$ agree even if $abx$ is all red.
* If $ab$ is blue, the bits of $a,b$ differ. For the tests on $x$ to disagree, $ax,bx$ must have the same color. Both must then be blue by the exclusion of a singleton blue edge on $abx$. If $ac$ were blue, then $bc,cx$ would both be red, again giving exactly one blue edge in $bcx$. So $ac$ is red. Likewise $bd$ is red.

Thus only a blue adjacency permits a complementary pair, and only at the unique red side on each contact. This proof uses the colors of all the indicated edges, without requiring $abx$ to be in the chosen subfamily. The conditional table still applies. Each adjacency has probability $1/8$ of joining two missed contacts, and the expected number missed is $n/4$. The matching estimate gives the claimed upper bound. The numerical comparison to $\alpha(K)$ in [Section 5](adaptive.md#5-from-local-savings-to-a-cover) uses only the table and the triangle-free subcubic graph with its shared-edge colors. $\square$

**Lemma 2.** A group of $r\ge1$ contacts containing a common physical edge can be repaired at expected cost

$$
\frac{1-2^{-r}}2 .
$$

**Proof.** Buy that edge if any group member needs repair. Its ends have to agree if red and differ if blue for repair to be needed. Conditional on either assignment with that relation, each distinct third vertex has just one bit causing a miss. These bits are independent. $\square$

## 2. Mixed owners

In one maximum packing of size $k$ use the [residual page convention](multiple.md#statement-and-strategy). Take disjoint sets of exceptional owners as follows.

* A set $X$ of type 3, with the same marks and core as in [the type 3 theorem](all-type-three.md).
* A set $D$ of type 2, each with at least two ordinary pages.
* A set $U$ of $b$ owners without a residual page.

Let $m$ be the number of other exceptional owners. On the graph delete the edges of those $m$ owners, the bases of $D$, and the fixed payments of the one-mark members of $X$ (their marked positions and opposite spokes). Each deleted edge is bought in the covering procedure.

Color the positions of $U$, the legs of $D$ and the positions of core owners blue. Color all other remaining edges red. Delete and pay every blue edge that is the only blue edge of some triangle in this graph. One can also delete and pay extra blue edges. Write $p$ for the total number of blue edges deleted in this step. No further triangle can have a unique blue edge, since all deletions are of physical edges.

Consider just the contacts in the remaining graph containing an edge of $U$. Partition these into any number of groups sharing a common edge within each group, of sizes $r_1,\ldots,r_j$, and a remaining subfamily whose edge-intersection graph $K$ is triangle-free. Either part can be empty.

**Theorem 3.** With this setup,

$$
\tau(G)\le 2k+m+\frac12
\left(p-b+W(K)+\sum_{i=1}^j(1-2^{-r_i})\right).
$$

The bound is strict if $X$ is nonempty. One may replace $W(K)$ by $\alpha(K)$ with strict inequality whenever $K$ is nonempty.

**Proof.** Start with the [two-page construction](multiple.md#5-the-cover), initially treating all of $U$ as unchosen. This gives an expected cost at most $2k+m+b$, strictly less when $X$ is nonempty. The construction buys all uncut blue positions outside $U$. Remove the three purchases of each owner of $U$, which are distinct exceptional edges and used by no unit payment. Buy all uncut positions at $U$ using the same vertex bits. Supply fresh independent fair bits at vertices where none was needed before. This change saves $3b/2$ in expectation. The extra $p$ blue positions including the obligatory ones cost at most $p/2$ more since each uncut position has already been bought. The graph deletions describe these purchases only. They do not alter the packing, its types, or the type 3 experiment.

Only triangles touching $U$ could have lost their payment. A triangle using a deleted edge has been paid, and any remaining triangle touching $U$ has at least two blue edges. Three blue edges guarantee a purchase. With two blue edges it is one of the listed contacts, so use Lemmas 1 and 2. Everything is evaluated on the same cut. The estimates use linearity of expectation and require no independence from the original purchases. Combining the costs proves the bound. $\square$

For instance the factor two follows whenever

$$
2m+p+W(K)+\sum_i(1-2^{-r_i})< b+2.
$$

Equality in this test is sufficient as well if $X$ is nonempty. The criterion allows many contacts to share a single edge. It does not guarantee the displayed condition for every packing.

## 3. Local check

Use Python 3.10 or later with assertions enabled, the standard library and a shell with diff. From this folder run

~~~sh
python3 -B mixed-repair.py | diff -u mixed-repair.log -
~~~

Expect no differences. The [script](mixed-repair.py) adapts the [original matching check](adaptive-check.py) to require exactly one red edge on each selected contact, discard layouts with a singleton blue edge and allow arbitrary omission of other contacts. It works with the two adjacent contacts and their immediate selected neighbors, up to renaming tips. Further graph edges are unnecessary for checking these local conditions. The [output](mixed-repair.log) records 433 valid local choices, including 86 with unselected contacts and 41 with all-red triangles. These checks supplement Lemma 1. The mixed cover deduction uses the written proof.
