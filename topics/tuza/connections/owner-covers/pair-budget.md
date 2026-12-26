# Simultaneous bounds for arbitrarily many owners with two-owner and three-owner demands

Proposed proof, 25 December 2026. Builds on [the simpler proof](checkpoint.md), the [unit lemma](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/packing-units/units.md) and [the first pair exchange](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md#first-exchange). [Agent-assisted review](pair-review.md) passed. No formal verification.

## Statement

Fix $r$ exceptional owners of type 3 in a maximum packing with $k$ owners and $m$ other exceptional owners. There is no restriction on interactions. Let $L$ count the pair demands among the chosen owners, that is, triangles with two chosen owner edges and a third edge of $R$. Choose independent fair vertex bits and let $P$ be the expected minimum number of edges required to meet just the pair demands whose two owner edges both cross the cut. Thus $P\le L/4$, since at each pair demand the bit at the common endpoint must differ from the two other bits. In particular $P$ is also at most half the number of distinct chosen owner positions covering the pair demands, for any such cover. If $v$ is the number of distinct third edges of pair demands, then $P\le v/2$, by purchasing the third edges with equal endpoint bits.

**Claim.** We have

$$
\tau(G)\le 2k+m+\frac{11}{13}\left(P-\frac{r}{18}\right).
$$

Thus when all exceptional owners have type 3, $L\le2r/9$ suffices for Tuza's inequality, as does $v\le r/9$ regardless of $L$. The bound is strict with $r>0$ and no pair demands. It allows arbitrarily many three-owner triangles without bounds on the sizes of their components.

## Two purchase rules

Use the terminology and independence lemma of [the first proof](checkpoint.md). Mark every chosen owner position opposite a packed spoke. At least one mark occurs in each chosen owner. Every pair demand contains two marked positions by the first pair exchange. Every three-owner triangle contains at least two marks by [the two-mark lemma](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/triples.md).

More generally we may retain any subset of the marks hitting each chosen owner, pair demand and three-owner triangle. In particular the [localized labels](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/labels/localization/localization.md) suffice if each chosen owner with no labels retains one arbitrary mark. Write $d_X$ for the number of retained marks of owner $X$ and $h$ for the sum. In both covers take all three edges of each of the $m$ remaining exceptional owners.

In the first cover buy all $h$ retained marks. At each owner independently choose one of its retained marks uniformly and request the opposite spoke. The purchase and request cover that owner and all pages.

In the cut cover buy the edges with equal endpoint bits in each chosen owner. At a split owner where the unique selected edge has a retained mark, request the opposite spoke. Otherwise at a split owner buy the opposite spoke separately, even if it is packed. At a monochromatic owner no request is necessary. This meets all three-owner triangles. Add a minimum cover of the missed pair demands at expected additional cost at most $P$.

For either rule, charge a packed unit face one extra payment if it receives requests on at least two distinct edges. As in the first proof, twice the number of packed faces in each unit plus these charges suffices to cover that unit and every request. Write $A_F,C_F$ for the probability of a charge at $F$ in the first and cut rules respectively. As the cover minimum is at most either expected cost, writing $D=\tau-2k-m$ gives

$$
D\le h-2r+\sum_F A_F, \qquad
D\le (r-h)/4+P+\sum_F C_F.
$$

## Comparing the two charges on the same face

At a packed unit face $F$, let $N$ be the number of retained marks opposite its edges. Give each such mark of owner $X$ weight $1/d_X$, and let $W$ be the sum of these weights. Then $N/3\le W\le N$, $\sum_F N=h$ and $\sum_F W=r$. We claim

$$
C_F+(2/11)A_F\le (3/44)N+(23/396)W.
$$

If $N\ge14$, the right hand side is at least $14(3/44+23/1188)>13/11$, which bounds the left hand side. For $N=0$ both sides vanish. Otherwise record three nonnegative counts $i,j,k'$ on each of the three face edges, counting the available marks from owners with respectively one, two or three retained marks. The two probabilities that this edge receives no requests are

$$
x=(3/4)^{i+j+k'},\qquad
p=\mathbf{1}_{i=0}(1/2)^j(2/3)^{k'}.
$$

For the cut this uses independence within a face, which holds in the presence of pair demands by the same-tip exclusion. For the first rule the available requests at one face are from different owners. In both rules the three events that a face edge receives no requests are independent. With the three corresponding probabilities $a,b,c$ the fee probability is $1-ab-ac-bc+2abc$.

The [exact check](joint.py) tests all 108,598 arrays with $1\le N\le13$ up to sorting the three edge totals. There are no exclusions. It evaluates $6W$ by summing $6i+3j+2k'$ and multiplies the desired inequality by 2376 and the product of both probability denominators. Run `python3 -B joint.py` with assertions enabled. The minimum slack divided by $W$ in this finite range is $19/22176$.

Multiply the first bound for $D$ by $2/11$ and add the second. Summing the face inequality cancels $h$. The coefficient of $r$ is $1/4-4/11+23/396=-1/18$. Thus $13D/11\le P-r/18$, as claimed.
