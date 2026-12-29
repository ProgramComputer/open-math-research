# Review of the shared-label extension

29 December 2026 UTC. Independent agent-assisted review for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). I checked [shared.md](../../shared.md), the [supplied checker](../../shared.py), the [rank exchanges](../../../heads/REVIEW.md#2-rank-exchanges) and the use of [the paired paths](../../core.md#6-what-the-reduced-rows-rule-out). See [input digests](inputs.sha256) and [the two-cover review](review.md).

**Verdict.** Proposition 1 and Corollary 2 pass, with a local clarification in the definition of the two edge families. The assertion that every endpoint lies outside $\lbrace a,c\rbrace$ needs the qualification below. The clarification preserves both conclusions. No Lean or Rocq verification.

## 1. Which edges belong to the families?

The intended application has an idle receiver $acT$. A row vertex representing $acT$ itself does not then occur. For general $acT$ the sentence excluding $a,c$ and $T$ from the two families is too broad as written. If $aT$ is active, it is a vertex of the row at $a$ with other head $c$, and $cT$ exists. The literal rule can include its incident edges. Base uniqueness identifies this vertex without excluding it.

A direct example uses owners at $a$ with outside heads $c,b,d,e,f$ on the consecutive tips $T,R,S,J,K$ of a five-cycle. Give $c$ a second, disjoint five-cycle on tips $P,L,Q,W,Y$ with outside heads $g,h,i,j,l$, respectively. Use only owner edges, both sets of cycle edges and empty $M$. The [boundary check](check.py) gives all ranks ten. Both active rows expand strictly and all natives have at most one active leg. The edge $cb$ from $aTR$ meets the literal test in $E_a$, with one outside head $c$ and a tip $T$. Here $E_c$ is empty.

For publication I recommend either specifying an **idle** receiver, or using the definition from the crown proof, in which at least one endpoint lies in

$$
I=\lbrace u\notin\lbrace a,c\rbrace \mid uT\in F\rbrace .
$$

The other endpoint cannot represent $acT$ either, since the resulting ordinary contact would activate both legs at the incoming owner. The statement with the literal families also follows. If $aT$ is active, then $cT$ is inactive. An edge of $E_c$ would supply a genuine alternate $cdT$ from a different owner in row $c$. [Lemma 3 of the crown proof](../../core.md#6-what-the-reduced-rows-rule-out) rules out its active opposite leg $aT$. That proof only needs the minimum degree in row $c$, the one-leg condition, the ranks and the absence of exterior triangles. Its two simultaneous ordinary labels differ because one contains $T$ and the other avoids $T$. The symmetric case is identical. Thus the cross-intersection conclusion is vacuous at an active receiver. In the nonvacuous case both families exclude the native at $T$.

## 2. Removing the two label coincidences

Write $bh,dk$ for disjoint clean edges in the two families, oriented with $bT,dT$ present. The four outside heads are distinct and avoid $a,c$. If the two labels differ, the disjoint-edge exchange applies. Owners of $bT,dT$ have disjoint heads when distinct and can be moved to their own spoke triangles except for the crossed obstructions $bkT,dhT$. In the first case use $abT,ckT$ and the three spoke triangles on $ah,cd,bk$. In the second use $ahT,cdT$ and spoke triangles on $ab,ck,dh$. Each gains one including the two contacts. Hence the labels agree.

At $aR$ another neighbor $aJ$ exists by minimum degree. Its outside head $j$ cannot equal the outside head on $cR$, since $jRJ$ and $cRS$ would activate the two legs there. If $j$ is the outside head on $cS$, use $aRJ$ instead of $aRS$ and move $ajJ$ to $ajS$. The freed $aS,jS$ are unused by $cRS$. This repairs the repeated label for each version of the exchange, including either crossed obstruction. The same calculation works if $bT$ and $dT$ have a common owner, which must be moved only once. Therefore $j$ differs from all four outside heads. Unless $bjT$ is native, the new clean edge $bj$ would again give disjoint edges on different labels. Reversing the roles gives $dyT$ native with $y$ outside those four heads and $y\ne j$.

The next neighbors have outside heads $l,r$. Since $jT$ is owned by $bjT$ and $l\ne b$, the edge $jl$ is clean. Its label $JL$ differs from $RS$, forcing $l\in\lbrace d,k\rbrace$. Similarly $r\in\lbrace b,h\rbrace$. These two new clean edges are disjoint, so $\lbrace J,L\rbrace =\lbrace V,W\rbrace$. No equality with either earlier tip is possible, using absence of an exterior triangle for $L=S$ or $W=Q$.

* If $P=S$, the equality $V=J$ gives exterior triangle $RSJ$. Thus $V=L,W=J$. If $l=d$, then $dSL$ activates the second leg of $cdS$. Hence $l=k$. Also $r=b$ would give $bRJ$, activating both legs of $abR$. This explains the single choice $r=h$ in the checker. The exchange using $aSL,cRS,akR$ uses the released $aS,aL,cR,cS,aR,kR$. The choices at $T$ use $aT,bT,cT,dT$. The four spoke triangles on $ah,ck,bj,dy$ use eight distinct heads.
* If $P=R$, the equality $V=L$ gives exterior triangle $RJL$. Thus $V=J,W=L$. When $r=h$, the move $chS$ uses legs released by $ckS,ahS$, while $cJL$ uses those from $cyJ,chL$. The other moves have the indicated disjoint spokes and legs. Exchanging the rows gives the $l=k$ version. When $r=b,l=d$, swapping the two pairings at $L$ uses exactly the four freed legs there. At $T$ the new legs come from $acT,dyT$, so $bjT$ stays. The three spoke bases are disjoint. In each case the displayed eight deletions and nine additions in $K=(F-M)+xU$ give a gain of one.

These exchanges establish cross-intersection without a global support-label choice.

## 3. Corollary and scope

Use all ordinary contacts as the row graphs. Strict expansion is still needed to exclude the four-cycle obstruction in the classification. The shared-label proof supplies the cross-intersection step, while the earlier exclusion of active opposite legs already uses different labels. For the final two-path exchange, if the witnesses on $bh$ and $kb$ from the two rows shared a label, the two $b$ legs would be on distinct tips by packing. Those tips would be joined by the ordinary label itself. Then the contact in row $b$ would activate the opposite legs at the two source owners. This contradicts the one-leg condition. The exchange's possible third ordinary contact uses $T$, which the other two labels avoid.

All further disjointness of simultaneous ordinary witnesses follows from at most one list entry per tip in the two-cover construction. The result therefore gives exactly the [same reduction](review.md#scope-against-the-source) under expansion of each full ordinary row. It does not impose independence of the active heads, and does not resolve general transfer or Tuza's conjecture.

## 4. Reproduction and boundary checks

Use Python 3.10 or later with assertions enabled and the files in the [digest record](inputs.sha256). I used Python 3.13.5. From this directory expect matching digests and no differences.

~~~sh
shasum -a 256 -c inputs.sha256
python3 -B ../../shared.py | diff -u ../../shared.txt -
python3 -B exchanges.py | diff -u exchanges.txt -
python3 -B check.py | diff -u check.txt -
~~~

The supplied output matched exactly. The [independent computation](exchanges.py) used the earlier independent [rank solver](../audit.py) to optimize over all triangles on each local graph, without supplying any proposed replacement triangles. Both initial alignments have ten choices at $T$. Each of $bT,dT$ is free, attached to the opposite crossed head or attached to a fresh auxiliary head, giving nine combinations. The tenth case uses their common owner $bdT$. In all twenty cases the rank of the local graph with spokes exceeds the native count by exactly one. The same is true in the five terminal cases. The [recorded results](exchanges.txt) also verify the shared five-cycle construction for two, three and four rows. Each row has a five-cycle as its full ordinary graph, so degree two forces use of every label in every row. These instances meet the shared-label hypothesis and admit no support as in the original two-cover theorem.

The exact calculations check the local configurations. The deductions forcing those configurations and the general cover comparison are mathematical arguments.

**Integration note.** The coordinator adapted the paths for the research branch, standardized Markdown and regenerated the input digests for these files. The source question is linked at its original repository. The shared-label result now explicitly imposes the qualification from its review.
