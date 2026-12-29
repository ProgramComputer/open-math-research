# Paying for triangles among the heads by using the witnesses

Proposed partial theorem for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. No formal verification. The starting point is [the local designation argument](../local/local.md). We retain both rank upper bounds and its two-head packing of size $q$ in $F-M$. Call a tip exposed if incident with $M$. At every exposed owner require at most one leg used by ordinary contacts. At unexposed owners there is no such restriction.

## Two local exclusions

Write $a\to b$ if the owner $abR$ of a base $ab$ has an ordinary contact on $aR$. A base can have both arrows. Replace triangle-freeness of the head graph by these two conditions.

1. **Common end.** If $a\to h$ and $c\to h$ with $a\ne c$, then $ac$ is absent.
2. **Paired supports.** Suppose $abR,ahS$ have exposed tips and $aRS$ is ordinary. If $bhT$ is a native owner, $aT$ is absent.

The second condition only excludes an actual obstruction. If $aT$ exists, both $abT$ and $ahT$ are alternates. Neither exclusion limits the number of head triangles as a function of the active rows. In particular, no triangle is forbidden solely for having three arrows.

**Proposition.** Under these conditions $\tau(F+xU)\le 2q$.

## Restoring the local exchanges

Only the spoke exchanges and the check on dropped bases need new arguments. We detail the substitutions to make the weaker hypothesis explicit. For a request $abT$ with supporting contact $aRS$, its partner has the form $ahS$. Both supports are exposed. As in the local argument $T$ lies outside $R,S$. In every attempt to move a native owner $bhT$ away from leg $bT$, condition 2 excludes exactly that collision with the spoke $xah$. Thus if $aT$ is free we can still add $aRS,xah,abT$, moving the owner of $bT$ if present. The packedness conclusion follows.

For a receiving owner $acT$ and an opposite ordinary contact $cTV$ with partner $cdV$, condition 1 gives $h\ne d$, since $a\to h$ and $c\to d$ and $ac$ is present. Thus the two spokes $xah,xcd$ are disjoint in edges. An owner of $bT$ cannot have other head $a,c$ by packedness of $acT$, or $h$ by condition 2. The forced exception is again $dbT$, giving the same second active leg and uniqueness conclusion as in the local proof. This applies also to requests entering an unexposed owner. Similarly, in the two-opposite-contact exchange at an unexposed owner, the two partners at heads $a,c$ cannot have a common outside head by condition 1.

For opposite supported requests at $acT$, say from $abR,cdP$ with partners $ahS,ckQ$, condition 1 makes $\lbrace b,h\rbrace$ disjoint from $\lbrace d,k\rbrace$. The owners $bhT,dkT$ are excluded by condition 2. Thus when the supporting labels differ the exchange to

$$
aRS,\quad cPQ,\quad abT,\quad cdT,\quad xah,\quad xck
$$

is valid after moving any owners of $bT,dT$ to their spokes, except for $bkT$ or $dhT$. In the first case use $aRS,cPQ,abT,ckT,xah,xcd,xbk$ for the six removed owners. This does not require freeing $dT$. Use the symmetric exchange for the second case if $bkT$ is absent. As before there would be a gain. These arguments supply all local exchange conclusions used in Theorem 4 of the local proof.

## The triangle of dropped bases

The base cover contains every head edge. For the spoke cover, suppose that a head triangle loses all three bases. Every dropped base belongs to a supported, blocked, exposed owner. It has a unique arrow, and its support contact has been selected in the ordinary-label assignment. Condition 1 forces the three arrows to form a directed cycle, say $a\to b\to c\to a$. Write the three native owners as $abR,bcP,caV$.

For each of the heads $i=a,b,c$, take the selected witness on its outgoing owner and write its partner as $ih_i S_i$. The witness at $i$ uses the active leg of each of these two owners. The partner base cannot be either triangle side incident with $i$. One is already the starting base, and on the incoming base the other head carries the unique arrow. Thus every $h_i$ lies outside $\lbrace a,b,c\rbrace$. Moreover $h_a,h_b,h_c$ are pairwise distinct by condition 1, applied to the partner arrows. Finally the three witness labels are distinct, since a label was assigned just one contact, and the three heads differ.

In $(F-M)+xU$ remove the six owners. Insert the three ordinary contacts, the three spoke triangles $xih_i$, and the triangle $abc$ itself. The ordinary contacts use only released legs and distinct ordinary labels. The spokes have disjoint endpoints on their bases, and the last triangle uses precisely the three other released bases. This is a packing of size $q+1$, a contradiction. All head triangles therefore retain a base in the spoke cover.

The exterior row graphs remain triangle-free by absence of exterior triangles. All other counts, including the savings at unexposed owners and the one-step matching, are unchanged. The two cover costs still sum to at most $4q$. This proves the proposition.

## Obstacle and next step

The exchange uses condition 1 to forbid a collision of two partner spokes. A shared outside head would permit at most two of the three auxiliary spokes by this argument. Condition 2 is needed when the two contacts at a row force an alternate whose other leg is on the base joining the two outside heads. The natural next test is a choice of witnesses and their partners with disjoint spoke endpoints for each threatened triangle, while retaining the one-contact-per-label property. No proof for arbitrary head graphs is asserted.
