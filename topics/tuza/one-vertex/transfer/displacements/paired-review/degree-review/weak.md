# Boundary tests when ordinary vertices have degree one

29 December 2026. Agent-assisted investigation separate from the [degree-two review](review.md). These examples concern local proof steps. None refutes transfer. The proposed lemma below has no independent or formal review.

## A restriction on a weak receiver

Assume the rank, packing and one-leg hypotheses of [degree.md](../../degree.md). In each ordinary row take its 2-core, obtained by repeatedly deleting vertices of degree less than two. Each remaining vertex has at least two neighbors within the core.

**Proposed lemma.** Suppose $abR$ is represented by a core vertex $aR$. If $abT$ is an alternate and $acT$ owns $aT$, then every alternate $acV$ has $aV$ packed. No assumption on the degree of $aT$ is necessary.

**Proof.** Suppose $aV$ is free. Choose a core neighbor $alP$ of $abR$ with $blT$ not native. There is at most one forbidden choice by packing. Since $aR,aP$ both belong to the core, a demand from either one must have packed receiving leg by the first exchange of [Lemma 3](../../core.md#6-what-the-reduced-rows-rule-out). It follows that $bV,lV$ are absent. The tips $R,P,T$ are distinct by packing, and $V$ is distinct from all three by freeness.

Delete $abR,alP,acT$ and insert $aRP,xal,abT,acV$. To free $bT$ if needed, replace its owner $biT$ by $xbi$. Here $i$ avoids $a,c$ by packing and $l$ by choice. Similarly replace the owner $cjV$ of $cV$, if present, by $xcj$. Here $j$ avoids $a$ by freeness and $b,l$ by the two absences. If both owners exist and $i=j$, replace $xcj$ by $ciT$ instead. Its base comes from $cjV$ and its legs come from $acT,biT$. All inserted triangles are now disjoint in edges, giving an impossible gain in $(F-M)+xU$. $\square$

The same argument does not force an inactive opposite at the next receiver. In all examples below take lower-case vertices as heads, upper-case vertices as tips, and $M$ empty. Form $F$ from all native triangle edges, the listed ordinary labels and any indicated extra legs. Reproduce the ranks and one-leg tests with [check.py](check.py) as in [the review](review.md#4-reproduction).

~~~text
Natives   abR apP aqL arM asN acT ahS agV chV gzQ bzT zwW huY
Labels    RP PL LM MN NR TS VQ TW VY
~~~

All ranks are 13. The five-cycle on $R,P,L,M,N$ is in row $a$. The alternate $abT$ demands the degree-one vertex $aT$. Its only ordinary neighbor is on base $ah$, dirty for $acV$ because $chV$ is native. The alternate $acV$ has $aV,cV$ packed with both opposite legs $gV,hV$ active. The first lemma protects the receiving leg from being free, but this example prevents iteration of the full core classification through the weak vertex.

## A three-head receiver whose outside partners have degree one

~~~text
Natives   abB ahH akK ajJ cbR ckS chU cjV acT bjT hiT ikP jkQ
Labels    BH HK KJ JB RS SU UV VR TP TQ
~~~

All ranks are 13. The two four-cycles in rows $a,c$ issue demands on the idle $acT$ with incoming heads $b,h,j$. The other matching pair $hkT$ is absent. The owner $bjT$ has active $jT$, and the owner $hiT$ has active $iT$. Both active vertices have exactly one ordinary neighbor, whose outside head is $k$. Thus the two auxiliary exchanges requiring a partner different from $k$ in Lemma 2 cannot be used. It is insufficient to impose degree two only in the two rows issuing the demands.

There is a further obstruction to simply retiring the endpoints $b,j$ as sources while retaining the opposite vertices of these four-cycles. Add a free leg $kB$. The ranks remain 13, but $akK$ now has the alternate $akB$ demanding the retired $aB$. Alternatively append the native $kzB$ in place of the free leg. All ranks become 14 and the same demand occurs. Exchanging $kB$ for $hJ$ or $kzB$ for $hzJ$ gives the analogous examples at $aJ$. Consequently a proof using partial retirement has to account for demands from the opposite vertices of the cycle itself. Withholding the entire bipartite component avoids this particular problem.

**Integration note.** The coordinator adapted the paths for the research branch, standardized Markdown and regenerated the input digests for these files. The source question is linked at its original repository. The shared-label result now explicitly imposes the qualification from its review.
