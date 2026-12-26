# Independent review of the one-vertex extension

26 December 2026. Agent-assisted mathematical and readability review of the draft *A single additional vertex above an independent triangle transversal*, SHA-256
`ffa172528deb73df6c5e0b51bd3abb43f486713457e4a20ff5df6ac807ef1cf6`.

**Verdict.** The argument proves Theorem 1 for the stated class of finite simple graphs. I found no mathematical gap. The general conjecture remains open in this argument. For instance, $K_5$ cannot have the partition because a clique can contain at most two rows, one color and $z$. This review covers the written proof only. There is no Lean or Rocq claim or priority assessment.

## Comparison with the conjecture

I checked the unnumbered conjecture in §1, printed p. 382 of [S. Aparna Lakshmanan, Cs. Bujtás and Zs. Tuza, *Small Edge Sets Meeting all Triangles of a Graph*](https://doi.org/10.1007/s00373-011-1048-8) via the [available journal text](https://www.academia.edu/54638779/Small_Edge_Sets_Meeting_all_Triangles_of_a_Graph). Taking the parameter there to be $\nu(G)$ gives exactly the draft's inequality, and the inequality implies the parameterized form by monotonicity in that parameter. Packing allows shared vertices and covering uses edges. The additional hypothesis is equivalent to the existence of an independent vertex set meeting every triangle after deleting $z$.

The coauthored paper credits the Eger 1981 statement, published in *Finite and Infinite Sets* (1984), p. 888, in reference 16. Reference 18 is [Tuza's 1990 paper](https://doi.org/10.1007/BF01787705). I confirmed the latter's bibliographic details but did not obtain its full text. The statement comparison uses the coauthored restatement.

## Independent check of the proof

**The two minima.** The first choice minimizes order among counterexamples in the class. Every remainder keeps $z$. Deleting edges and inserting a row–color edge preserve the class. In particular, a graph missing a row edge to $z$ can use the order bound. Only the base graph in (1) needs every row adjacent to $z$. The second choice minimizes row count among instances of (1) on fewer vertices with $d_y\ge1$. In Lemmas 5 and 7 the smaller base retains all its row edges to $z$, so the new distinguished row must have degree zero among surviving rows. In Lemma 8 the deleted edge $zt$ is a color edge, so the same minimum still applies.

**Lemmas 2–4.** In the matching reduction the only packed edges outside the deleted row are the matching edges, plus $wz$ when appending $xwz$. The row $w$ is unmatched, so this triangle shares no packed edge. When $d_x=1$, the set of common colors and the set of positive neighbors, if both nonempty with no distinct representatives, are the same singleton. This justifies the last case. In Lemma 3 equality forces $\nu(G)=\nu(R)+d_x$ and tightness of $R$. A cover of $R+yt$ would save one payment if restoring $yt$ left $\tau$ unchanged. Swapping the packed triangle gives $\nu(R^\ast)\le\nu(R)$, while $\tau(R^\ast)\ge\tau(R+yt)-1$ gives the converse by the order bound. In Lemma 4 an existing positive neighbor would give a packing extension by one and a cover extension by two even after adding $ws$.

**Lemmas 5–6.** The saturated matching argument compares a packing in $R$ with a cover of $R+yt$. Every assigned color is the unique positive neighbor of its leaf by Lemma 4. Any other common color is unused and could replace that assignment, forcing it to be positive too. An unused positive neighbor of $y$ yields the extra packed triangle claimed. The star is a component of the row graph. For inactive $t$, any new vertical triangle uses a paid row edge. For positive $t$, no leaf sees $t$, so the only new triangle uses $yz$. In the deficient case of Lemma 6, if the matching size stayed fixed, the cover of $T_y^+$ would cost $r$ even if it included $t$. The cover comparison permits using $yt$.

**Lemmas 7–8.** If a tight graph $H$ allows an extension from $F$ by $q$ triangles at cost at most $2q$, the entire chain

$$
2\nu(H)=\tau(H)\le\tau(F)+2q\le2\nu(F)+2q\le2\nu(H)
$$

is equality. This applies separately to $R$ and $R^\ast$. In Lemma 7 their respective remainders are $B+wt-wz$ and $B$, with $q=r+1$. In $R^\ast$ all triangles at $y$ are covered by edges incident to $y$, so the charge for $wt$ can be removed if a cover of $B+wt$ has the same size as a minimum cover of $B$. Tightness excludes this. In Lemma 8 both packed triangles survive the exchange because $c\ne t$. Their only edges outside $w$ are $yc,zt$. The same chain gives $\nu(D)=\nu(R)-2$ and tightness of both remainders. The critical comparison is

$$
2\nu(D)+1=\tau(R+yt)-4\le\tau(D+yt)\le\tau(D)+1=2\nu(D)+1.
$$

Without a remaining row neighbor, $y$ cannot form a new triangle upon restoration of $yt$ because $zt$ has been removed. Thus this descent really does contradict the second minimum.

**The last reduction.** Two members of $W$ allow two packed triangles sharing only $z$, with just $yz,zt$ to pay, contradicting tightness. For the unique member $w$, the alternating path construction simultaneously includes every always-matched row in a minimum vertex cover. Every new vertical triangle except $ywt$ uses such a row. Paying $wt$ covers both $ywt$ and $wzt$. The last packing uses only the matching outside $\lbrace y,w\rbrace$, so the claimed saving follows even for $r=0$.

## Readability

The roadmap and the separation into saturated and deficient matchings work well. I recommend three clarifications before manuscript publication.

1. Allow empty $A$ or $S$ explicitly. Define an inactive color as a nonneighbor of $z$ and specify that the star in Lemma 5 is a component of $R[A]$.
2. Explain the restriction $d_y\ge1$ with the path $yzt$. This path satisfies (1) with $d_y=0$. Restoring $yt$ makes a triangle and removing $yz$ destroys it. This example shows why the endpoint needs separate treatment.
3. State the tightness chain above once before Lemma 7 and display both bounds on $\tau(D+yt)$ in Lemma 8. Explain that [Puleo, Lemma 4.4](https://arxiv.org/pdf/1308.2211v3#page=10) supplies the matching construction. When $xz$ is present, $T_x$ treats only the triangles avoiding $z$, so the extra payments are essential.

These points concern exposition. The proof already supplies the required inequalities and reductions.

## Response after review

Defined inactive colors and the empty-part convention, gave the three-vertex example, specified the star component and added the tightness chain and the bounds after deleting a leaf. The hash above identifies the draft before these clarifications and Markdown formatting.
