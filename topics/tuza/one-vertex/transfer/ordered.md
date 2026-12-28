# Ordering the active heads to pass directed cycles

Research note for [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). This extends the [terminal argument](terminal.md) for the [matching transfer](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md). No Lean or Rocq claim.

## Result

Use the setup of the terminal argument through the hypothesis that the head graph is triangle-free and its active heads $A$ are independent. Keep the three packing numbers equal to $q$ and the specified two-head packing. We drop the acyclicity hypothesis on the terminal graphs.

For distinct active heads $a,d$, let $B(a,d)$ be the set of heads $b$ for which there are owners $abR,dbT$ and an edge $aT$. This counts a potential move from $abR$ to $abT$ in row $a$, displacing a leg of $dbT$. The leg $aT$ need not be packed. In particular $B(a,d)$ is a subset of the common neighbors of $a,d$ in the head graph.

**Theorem.** Suppose the active heads have a linear order with the following property at each $a$. At least one of the two alternatives holds.

1. At most one later active head $d$ has nonempty $B(a,d)$.
2. For each later active head $d$ we have $`|B(a,d)|\le1`$.

Then $\tau(F+xU)\le 2q$.

In particular the assertion holds with at most two active heads, with no bound on common neighbors. More generally, it holds if the graph on active heads joining pairs with a common head neighbor is a forest, by removing leaves first. It also holds if each active pair has at most one common head neighbor. In each case the conclusion bounds the cover by twice the old packing number.

## Which legs will be paid together?

Start by marking the active legs. In row $a$, from a marked leg $aR$ of owner $abR$, mark $aT$ whenever $abT$ is an alternate and $bT$ belongs to an owner $dbT$ for a later head $d$ in $A$. Take the closure. For now we allow a free leg to be marked. It has no owner from which to continue.

Why this rule? If we can switch all the marked owners from their bases to their marked legs, then every remaining displacement from one terminal to another has to go to an earlier head. Such a chain must stop. The price of the rule is a stronger local assertion. Even a long chain of markings must never require paying for a free leg.

**Lemma 1.** Every edge $aT$ on an alternate $abT$ of an owner with marked leg $aR$ is packed. In particular all marked legs are packed.

*Proof.* Suppose there is such a free $aT$. Use a shortest chain of marking steps followed by one alternate ending at a free leg. Within row $a$ write its tips as

$$
R_0,R_1,\ldots,R_\ell,R_{\ell+1}=T.
$$

The owners are $`ab_iR_i`$ for $0\le i\le\ell$, and the shifted triangles are $`ab_iR_{i+1}`$. The last step need not be a marking step. The tips are distinct, by shortening a repetition. Choose an ordinary contact $`aR_0 S`$ at the initial active leg. Its partner owner is $acS$. No $`R_i`$ equals $S$, since $aS$ is active and hence could start a shorter chain, and $aT$ is free. The heads $`c,b_0,\ldots,b_\ell`$ are distinct by base disjointness.

For each $`i<\ell`$ there is an auxiliary owner $`b_i d_i R_{i+1}`$ with $`d_i`$ later than $a$. Include an auxiliary owner also at $i=\ell$ if $`b_\ell T`$ is packed. Its other head may now be arbitrary. Every $`d_i`$ avoids $a$ by base uniqueness and avoids all $`b_j,c`$ by triangle-freeness. The auxiliary owners have distinct bases and are disjoint from the row owners and partner in the packing.

The list of auxiliary heads, in order of the steps, consists of constant consecutive blocks with no head in two different blocks. Indeed, in alternative 1 all but the possible final head are identical. In alternative 2 no earlier auxiliary head can recur, even at the final step. A repetition would give two different $`b_i`$ in the same $B(a,d)$, since an alternate ending at a free leg also counts.

In $K=(F-M)+xU$, remove all the row owners on the chain, their auxiliary owners and $acS$. Insert $`aR_0 S`$, $xac$ and all the shifted triangles. For each auxiliary owner at index $i$ do the following.

* At the first index of a constant block insert $`xb_i d_i`$.
* At every later index of that block insert $`b_i d_i R_i`$. Its edge $`d_i R_i`$ belongs to the preceding auxiliary owner because $`d_i=d_{i-1}`$. Its edge $`b_iR_i`$ belongs to the row owner just removed.

The first indices use disjoint pairs of spokes, also avoiding $xa,xc$. At an internal tip $`R_i`$ the shifted triangle uses the two legs to $`a,b_{i-1}`$. A replacement at that tip uses the two legs to $`b_i,d_i`$, disjoint from the first pair. Tips never repeat. Bases are used once and the only exterior edge used is the ordinary label $`R_0 S`$. All legs that were packed have been freed. Thus each removed member has a replacement, with one additional triangle. This contradicts $\nu(K)=q$.

## From the ordering to a cover

**Lemma 2.** The [incidence and matching argument](terminal.md#incidences) applies with marked legs in place of active legs.

*Proof.* Each marked owner has just one marked leg since the marked head belongs to $A$ and the other head does not. Every ordinary contact has both legs marked. Define the new terminals as the unmarked legs $aT$ of alternates $abT$ for owners with marked leg $aR$. By Lemma 1 such a terminal has an owner. Its mate points to a head outside $A$, so this owner has no mark and has only one possible terminal. Thus every native terminal replacement is disjoint from all marked legs.

Make the same three kinds of incidences as in the terminal argument. In rule 1 a marked leg suffices and neither leg may be a terminal. In rule 2 a terminal takes precedence even over a mark. In rule 3 use the marked owner and the new terminal. A conflict with a kept matching contact can still occur only at the mate of a selected terminal. If a shifted alternate $abT$ uses the mate of another selected terminal $dT$, then the owner at that mate is $dbT$. Were $d$ later than $a$, the closure rule would have marked $aT$. Equality is impossible because the base $ab$ is owned at $R$. Thus $d$ is earlier. The repair path strictly decreases in the order and ends. All other disjointness checks in the matching lift use only the properties just verified.

Consequently every matching in the incidence graph has size at most $q$. A bipartite vertex cover of size at most $q$ pays for the selected spokes, terminals, labels and bases as before. For each owner buy its marked leg if it has one and the corresponding spoke was selected. Otherwise buy its base. Each omitted base has its triangle through $x$ covered by the spoke, and its triangles through exterior vertices met either by a marked leg or by rule 3. All contacts are met by rules 1 and 2, and the heads induce no triangle. These at most $2q$ edges prove the theorem.

In the nine-owner example in the terminal note, the active heads are $a,b,c$ and their pairwise common neighborhoods are singletons. Alternative 2 therefore applies even though the original incidence matching is too large.
