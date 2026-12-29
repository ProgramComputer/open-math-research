# When opposite switches can meet

Research note for ProgramComputer [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. Reviewed partial theorem. [Independent agent review](../adjacent-review/propagation-review.md). No formal verification.

Use the setup of [Theorem 1 of the cut note](https://github.com/ProgramComputer/open-math-research/blob/682dfc10f636c60a0a5cb33fe818c593d7fd1224/topics/tuza/one-vertex/transfer/cut/global-cut.md), except that active heads need not be independent. For now assume the head graph has girth at least six. Thus $`F`$ is a finite simple graph, $`U`$ is a set of heads, $`M`$ is a matching outside $`U`$, and $`x`$ is a new vertex with neighborhood $`U`$. Suppose

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q
$$

and fix an edge-disjoint packing of $`q`$ triangles of $`F-M`$, each with two heads. Each head edge is the base of one packed triangle since otherwise we could add its triangle through $`x`$. Write $`abR`$ for the owner of base $`ab`$ and legs $`aR,bR`$, with $`R`$ exterior. A leg outside the packing is free. A contact $`aRS`$ has one head and exterior label $`RS`$. A contact on a label outside $`M`$ is ordinary. Each contact uses a packed leg, and both legs of an ordinary contact are packed. Otherwise a contact with two free legs augments in $`F`$, or an ordinary contact with one packed leg replaces its owner together with the triangle on its base through $`x`$. No triangle is wholly exterior.

## Propagation

Place the label $`RS`$ on both legs of each ordinary contact $`aRS`$. Propagate labels along every arc $`aR\to aT`$ whenever $`abR`$ is an owner and $`abT`$ is a triangle of $`F`$ at an exterior tip $`T\ne R`$. Interchanging the heads, the rule applies also to $`bR\to bT`$. Propagation stays within one head. Keep the union of all labels reaching each leg, including zero-step paths.

**Lemma 1.** No label reaches a free leg. If both legs $`aT,cT`$ of a single owner $`acT`$ receive labels, the union of their label sets is a singleton.

*Proof.* For a label reaching a leg at $`a`$, choose a shortest path from either initial leg of that label at $`a`$. Write $`aR_0,\ldots,aR_\ell`$ for its vertices. Let $`aR_0S`$ be the initial ordinary contact, with partner owner $`ahS`$. The tips on the path are distinct and exclude $`S`$. A visit to $`S`$ would give a shorter path from $`aS`$. Write $`ab_iR_i`$ for the owners before the last vertex. The heads $`h,b_0,\ldots,b_{\ell-1}`$ are distinct by uniqueness of bases. The shift uses $`ab_i R_{i+1}`$ instead of $`ab_i R_i`$. It releases $`aR_0`$ but requires the last leg and may use some other packed legs $`b_iR_{i+1}`$.

For each such other packed leg remove its auxiliary owner $`b_i d_i R_{i+1}`$ and use $`xb_i d_i`$. The head $`d_i`$ differs from $`a`$ by base uniqueness, and does not neighbor $`a`$ by triangle-freeness of the head graph. The auxiliary heads $`d_i`$ are distinct since a repeat would give a head four-cycle. The auxiliary replacement spokes are therefore pairwise disjoint, and disjoint from the spokes for $`xah`$.

If the last leg is free, remove all owners before it on the path, their auxiliary owners and $`ahS`$. Insert the shifts, the auxiliary spoke triangles, $`xah`$ and $`aR_0S`$. The shift at $`i`$ uses one released row leg (or the free terminal leg) and one other leg released from an auxiliary owner or free. The tips are distinct, so all these legs are disjoint. This gains one in $`(F-M)+xU`$, which is impossible. The length-zero case is already excluded by the initial contact observation.

Now suppose the terminal owner is $`acT`$, and suppose distinct labels reach $`aT`$ and $`cT`$. Take the shortest path for each of these two labels, in its own row. Neither $`h`$ nor any $`b_i`$ equals $`c`$ on the first side, because the corresponding owner would have base $`ac`$. The analogous exclusions hold on the other side. Consider all vertices needed by one side, namely the path row head $`a`$, its neighbors $`h`$ and all $`b_i`$ (even in the absence of an auxiliary owner), and the auxiliary heads at distance two. The two such sets are disjoint. Indeed, the two rooted trees have depth at most two, no first edge in them is $`ac`$, and neither tree contains the other root. Any intersection would give a path from $`a`$ to $`c`$ avoiding $`ac`$ of length at most four, hence a cycle of length at most five.

Remove $`acT`$ once. On each side perform exactly the removals and insertions of the free-end argument. This uses both released terminal legs, allowing a path of length zero as well. On such a side the two insertions are the contact and the partner spoke triangle. Distinct head sets prevent all cross-conflicts except possible equality of exterior labels, which was excluded. Thus the two gains minus the shared terminal owner give a gain of one in $`(F-M)+xU`$, again impossible. $`\square`$

In particular, whenever the two legs of an owner are used by ordinary contacts, **the same label serves all those contacts**, and no alternate chain can carry a different label to either leg.

## Safe switches

Call a leg thick if at least two distinct labels reach it. An owner is thick if it has such a leg. The other owners are thin. Each thick owner has exactly one thick leg, and its opposite leg receives no label. Each thin owner sees at most one ordinary contact label, even counting contacts on both legs. It also sees at most one matching label since its legs have the same tip. These deductions follow from Lemma 1.

Choose any set $`Y`$ of heads. Buy the spokes $`xa`$ for $`a\in Y`$. For each thick owner with thick leg $`aR`$ and $`a\in Y`$, buy that leg instead of its base. For every other owner buy its base. This costs $`q+|Y|`$. Every triangle with at least two heads is covered, including those through $`x`$. Indeed there are no head triangles. If $`ab`$ is unpaid because $`aR`$ was purchased, the spoke $`xa`$ is present and any alternate $`abT`$ has thick $`aT`$ by propagation. Hence $`aT`$ was purchased also.

The deduction about switches and the rest of the argument only require that there are no head triangles, no reached free legs and no distinct labels on opposite legs after propagation. These last two conditions can be checked directly on any given packing. Girth at least six guarantees both without computation.
