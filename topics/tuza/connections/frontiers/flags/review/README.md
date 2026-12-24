# Independent review of the fractional triangle-packing notes

**24 December 2026. Nonblind, agent-assisted mathematical review.** I read the proposed arguments, reconstructed them from the definitions, checked the main cited inputs, and wrote separate finite tests. I found no mathematical gap in the four claims below. This verdict covers the supplied Markdown notes. The [stronger overlap proposal](overlap-proposal.md) is my own subsequent contribution and was subsequently checked separately by the orchestrator. I did not review the amplification or local-exchange constructions here.

| Reviewed claim | Verdict |
|---|---|
| [Ramsey comparison](../ramsey.md) on finite loopless multigraphs | Pass, including the optimal order and integer-cost interpretation |
| [Neighborhood pairing and density](../density.md) on simple graphs | Pass, including the disjoint and overlapping versions |
| [Elementary finite consequence](../elementary.md) | Pass, with an attribution suggestion below |
| [Local Ramsey bounds](../local-ramsey.md) | Pass, including the mixed estimates on simple graphs |

**Scope.** Write $t=\tau(G)$ for the minimum number of edges meeting all triangles, $k=\nu(G)$ for the largest edge-disjoint triangle packing, and $x=\nu^*(G)$ for the fractional packing optimum. All four notes concern $D=2x-t$ or a sufficient condition involving $x-k$. None proves $t\le 2k$ for all graphs. No Lean or Rocq proof or independent kernel check is claimed.

## Definitions and source comparison

I compared the simple-graph definitions with [Krivelevich, 1995, pp. 281–282 and Theorem 8, pp. 284–285](https://www.math.tau.ac.il/~krivelev/2.pdf#page=1) ([DOI](https://doi.org/10.1016/0012-365X%2893%2900228-W)) and [Liu and Zeng, v1, Conjecture 1.1 and §2](https://arxiv.org/pdf/2610.15539v1#page=1). [Erdős, 1988, §10](https://www.renyi.hu/~p_erdos/1988-27.pdf#page=10) explicitly attributes the same integral question to Tuza. I verified the metadata of [Tuza's 1990 article](https://doi.org/10.1007/BF01787705), but the Springer page was inaccessible during this review. This review therefore does not claim an independent inspection of that article.

[Chapuy, DeVos, McDonald, Mohar and Scheide, v2, pp. 2–4](https://arxiv.org/pdf/1012.0372v2#page=2) define the weighted packing and its dual, with nonnegative integer capacities, and identify the multigraph interpretation. A triangle is determined by three distinct vertices and one copy of each of their three edges. The reviewed notes use exactly that convention. In the weighted formulation the variable for one triangle can exceed one.

## Reconstructing the main estimate

Let $f$ be an optimum fractional cover. Finite LP duality gives $\sum f=x$ and truncation at one cannot spoil feasibility. If $t=0$, then $x=0$. Otherwise averaging cuts shows $|E(G)|\ge 2t$ and the copies of weight at least $1/3$ meet every triangle.

* **Ranking.** For $s\in[0,1/3]$ put $N(s)=|\lbrace e:f(e)\ge s\rbrace|$. Buying all copies at or above $(1-s)/2$ and the noncrossing copies at a cut crossing at least half those in $[s,(1-s)/2)$ gives $N(s)+N((1-s)/2)\ge 2t$. Any missed triangle would have a noncrossing copy below $s$ and two remaining copies strictly below $(1-s)/2$. At $s=0$ all surviving copies cross. At $s=1/3$ the middle interval is empty. If the claimed ranked inequality failed, the open interval from $f_{2t+1-i}$ to $1-2f_i$ would contain an allowed threshold with counts summing to at most $2t-1$, including when ranked weights tie. The pairing and cut agree with [Liu and Zeng, §3, Case 1, (3)–(6), pp. 6–7](https://arxiv.org/pdf/2610.15539v1#page=6). Their density hypothesis plays no role in this step. Distinct paired tail indices pay the total deficit $\sum_{i\le t}(1-2f_i)_+$, leaving one full copy of the tail sum plus all positive top excess. This establishes the joint budget in the note.
* **Conflicts.** The cut precedes the independent-set choice. A triangle in the conflict graph would require three distinct pairwise incident cut edges. Parallel copies cannot be adjacent. A bipartite graph has no triangle, so the three edges must be spokes with distinct leaves. Their three conflict witnesses form a triangle on the leaves with total weight below $3z<1$. An independent set and all low copies are triangle-free. With two low copies, strictness comes from $f<z$ even when the retained third weight equals $1-2z$. With two independent-set copies, the third low copy would certify a conflict. With three independent-set copies the cut suffices.
* **Counting and integration.** The selected complement costs $t+p-|I|$, so minimality gives $p\ge\alpha(J)$. Appending $h$ isolated vertices gives $p+h\ge a(\lceil t/2\rceil)$. A top candidate with weight $y\le1$ contributes $(2y-1)_+/4$ to the integral of $h$. A tail copy contributes $\min(y,1/4)$ to the integral of $p$. The open endpoints and any isolated jumps have zero length. This gives $4D\ge a(\lceil t/2\rceil)$ with the stated constant. I also obtained the needed integral budget directly from the cut comparison in [the separate proposal](overlap-proposal.md#the-global-budget).
* **Weights.** A partially bought bundle is unnecessary. If a projected triangle had no fully bought bundle, one could choose an unbought copy on every pair. A fractional triangle of weight $w$ on bundles of sizes $a,b,c>0$ lifts to weight $w/(abc)$ per realization, contributing $w/a$ on each copy of the first pair. Summing gives the unit constraints. Projection sums the weights and preserves the objective. Zero-capacity edges support no positive packed weight and can be covered for free before projection. The unscaled additive estimate would fail for arbitrary real capacities. One triangle with cost and capacity $1/8$ per edge has $x=t=1/8$, so $4D=1/2<a(1)=1$.
* **Order.** [Kim, Theorem 1.1 and (1), pp. 1–2](https://people.tamu.edu/~huafei-yan/Teaching/Math689/ramsey5.pdf#page=1) gives the claimed construction for every sufficiently large order and records the Ramsey upper bound due to Ajtai, Komlós, Szemerédi and Shearer. With $j=\lfloor\sqrt{b\log b}/2\rfloor$, the ratio $j^2/(b\log j)$ tends to $1/2$. Thus $a(b)\ge j$ eventually. Since $x\le t$, this supplies the lower order. In the apex example each base edge occurs in exactly one triangle and can be replaced by an incident spoke. The spoke cover is a vertex cover of the base. Hence $t=q-\alpha(H)$, and $t/2\le x\le q/2$ implies $x\sim q/2$ and $D\le\alpha(H)$. The order comparison is sharp up to constants along an unbounded sequence of simple graphs.
* **Integral implication.** The identity $2(x-k)=D+t-2k$ gives the stated sufficient condition and the necessary inequality $8(x-k)\ge4+a(k+1)$ for any strict failure. Monotonicity follows by taking induced subgraphs. Disjoint copies of $K_4$ have $x=2k$ and $t=2k$, so small packing loss is no general necessity for integral success.

## Companion arguments

**Density.** [Liu and Zeng, Lemma 2.4, pp. 3–4](https://arxiv.org/pdf/2610.15539v1#page=3) allows $\beta=c/n^2$ for $c>0$ in a simple graph, giving their $c^3/(36n^4)$. In the proposed simultaneous construction, a chosen neighborhood is independent in the original graph, including all edges outside $S$. No retained edge is internal to a class. At the vertex shared by two retained $C$ edges their other endpoints lie in the same partner class. This proves triangle-freeness. The additional cut confined to $W$ also works, since both retained $C$ edges must lie in $W$.

For the algebra use the density note’s notation locally, with $x=n^2/c$ and $k$ a nearest even integer to $x$. The stopping rule bounds $e_S(W)$ by $n^2r/(2k^2)$. The normalized expected saving is $(1-q/r)/(k-1)-s/r$ when $r>0$. For $r=1,2$ the bound on $q+(k-1)s$ follows by adding $(k-2)s$ to the bound on $q+s$. The remaining comparison with $1/(2x)$ reduces to $k-(k-x)^2\ge0$. For $r\ge3$ the auxiliary cut gives $q\le2u+s$. Substitution reduces the last comparison to $k(1-2/r)-(k-x)^2\ge0$, valid since $k\ge4$. For $r=0$ there are no remaining vertices. For $c=0$ no edge needs purchasing. All density denominators use positive vertex counts.

**Localization.** At fixed threshold, every triangle in $L\cup M$ has at least two copies in $M$. If two restored copies meet, disjointness of the assigned vertex sets puts their entire triangle inside a single block. This also proves compatibility of different local cover choices in the mixed argument. If $c_i<t_i$, then $(t_i-c_i)(t_i+c_i)\le 2h_it_i\le h_i n_i^2/2$ in a simple graph. For $c_i\ge t_i$ no exception is needed. The resulting charges integrate within the joint budget. In particular a tail copy with $y>1/2$ contributes at most $1/4+(2y-1)/4=y/2\le y$ even with the larger Ramsey exception charge.

For fractional overlaps, the rates of the distinct clocks at an endpoint sum to one including the private clock if needed. The union of both lists has rate at most two. Both endpoints therefore go to the index with probability at least $\lambda_i/2$. Cauchy–Schwarz on $b_i/|V_i|$ and $|V_i|$, using zero for empty sets, gives the factor $1/4$ in the density expectation. For Ramsey, taking $\lceil c/b\rceil$ disjoint copies of a triangle-free minimizer on $\lceil b/2\rceil$ vertices gives enough vertices to restrict to $\lceil c/2\rceil$. This proves the comparison of the two values of $A$ for $1\le b\le c$. The zero cases are harmless. The choice for each index in the mixed bound must precede the assignment, as stated. The original constants $4,16$ for Ramsey and $1/8,1/32$ for density all follow.

**Elementary version.** Given an exterior independent set, the completions have count $1+2^r$. When $r\ge d$ their average number of selected neighbors is at least $d/4$. Otherwise the conditional probability of selecting the vertex is at least $2^{-d}$. The event split is made on the distribution of the vertex and the independent set, so no assumption of equally likely exterior configurations is needed. Since every neighborhood is independent, the total number of incidences from a chosen independent set is at most $a^2$. The two cases give $a^2\ge bd/8$ using $d4^d\le2b$ in the second case. Combining with the Ramsey inequality gives $128D^2\ge bd$. The stated logarithmic choice and the strict sufficient test follow. When $b=0$ there is no admissible positive $d$.

## Independent exact checks

Use Python 3.10 or later with assertions enabled. In this directory run

```sh
python3 -B independent.py
```

I obtained this output with Python 3.13.5.

```text
PASS simple graphs 32768 triangle-free 5789 a [0, 1, 1, 2, 2, 2, 3]
PASS clocks 720 orders 93 assignments
PASS unequal clocks including private rates [3, 2, 1, 2, 1, 3] assignments 36
PASS capacity instances 256 unequal-copy cases 252 threshold tests 2550
```

The [script](independent.py) imports no code from the original package. On all labeled six-vertex simple graphs it computes the integral cover recursively by branching on a triangle, and maximizes the triangle-independent edge set by solving the pair conflicts. This tests the strongest density inequality for each graph, since $c-c^2/(2n^2)$ increases over the feasible range. It computes $a(0),\ldots,a(6)$ by restricting all six-vertex triangle-free graphs. Every smaller graph occurs after adjoining isolated vertices.

On 256 six-vertex instances with multiplicities in $\lbrace 0,1,2\rbrace$, including 253 seeded samples, it constructs feasible rational fractional covers at the level of individual copies. It checks the ranked budget and conflict properties at all interior discontinuities and once per open interval. The multigraph tests allow nonoptimal dual weights. They test the inequalities for those weights and do not compute the optimum fractional packing. For six cyclic three-vertex sets of weight $1/3$, the script enumerates all 720 clock orders, checks the exact joint probabilities, reconstructs the restored covers and compares the expected count with the direct edge sum. A second clock test uses three sets with rates $1/2,1/3,1/6$ and three private clocks. For each of their 720 possible orders it multiplies the conditional winning probabilities of successive clocks. It checks all single-vertex and pair probabilities against the resulting exact distribution. These finite checks supplement the proofs.

## Attribution and limits of novelty screening

* [Chapuy et al., published version](https://doi.org/10.1137/100803869) and [v2, §2, pp. 6–9](https://arxiv.org/pdf/1012.0372v2#page=6) give a square-root saving and the apex family. The published abstract omits the additive $+1$ present in Theorem 2.3 of v2. The order comparison in the notes is unaffected. Their conflict graph tests half-weight edges before a cut, whereas the proposed argument tests a wider range after a cut. I found no claim that the present bound is sharp in its constant or stronger on every finite instance.
* For an earlier use of the apex construction in a related triangle-independence problem, see [Puleo, Theorem 2.1 and proof, p. 2](https://arxiv.org/pdf/1705.04745#page=2). Puleo traces the construction to [Erdős, Gallai and Tuza, Theorem 5](https://doi.org/10.1016/0012-365X%2895%2900178-Y). I could confirm the latter article's metadata and abstract, but did not see that theorem directly. The fractional application in Chapuy et al. is explicit.
* For the elementary proof, add [Alon and Spencer, *The Probabilistic Method*, 3rd ed., pp. 321–322, Proposition 1](https://math.bme.hu/~gabor/oktatas/SztoM/AlonSpencer.ProbMethod3ed.pdf#page=340) ([publisher](https://doi.org/10.1002/9780470277331)). They use the same exterior conditioning and $1+2^r$ completions. See also [Alon, §2, pp. 3–4](https://web.math.princeton.edu/~nalon/PDFS/indrams1.pdf#page=3) and the cited [Davies, Jenssen, Perkins and Roberts, Theorem 3](https://arxiv.org/pdf/1606.01043#page=4) ([DOI](https://doi.org/10.1090/proc/13728)). The finite test is a corollary. The conditioning method is established.
* The comparison with Liu and Zeng is correct. Avoid broader assertions of priority for density improvements. [Yuster, Theorem 2.1, author text, p. 3](https://math.haifa.ac.il/raphy/papers/triangrich.pdf#page=3) ([published article](https://doi.org/10.1017/S0963548312000235)) already gives a gain linear in the density parameter for sufficiently large graphs with $m\ge\beta n^2$ and $t\ge(1-\beta^2/99)m/2$. His conclusion is $x\ge (1+\beta/99)m/4$. His [early preprint](https://arxiv.org/pdf/1009.0353#page=3) has weaker constants and a different power. The present finite estimate $D\ge t^2/(8n^2)$ has no near-maximal-cover assumption. [Baron and Kahn, Theorem 1.3](https://arxiv.org/pdf/1408.4870v2#page=2) allow the density to depend on the target ratio.
* I checked the title and abstract of [Chen, Diao, Hu and Tang](https://doi.org/10.1007/s00224-018-9860-7) on weighted sufficient conditions, and [Haxell, Kostochka and Thomassé](https://doi.org/10.1016/j.ejc.2011.09.024) on the other fractional comparison. [The generalized fractional result](https://arxiv.org/pdf/2609.35836#page=1) likewise bounds fractional packing in terms of integral packing. These differ from the present direction. [Norin and Sun, pp. 2–4](https://arxiv.org/pdf/1602.04370v1#page=2) use disjoint neighborhoods for a cut bound on a different sum.
* Recent Zenodo deposits by Nanjie Ma report stronger multiplicative constants for restricted families. I inspected the deposit descriptions and searched the included TeX for [distance-two shadows, bounded independence and split graphs](https://doi.org/10.5281/zenodo.25042359) and [surface, book, claw-free and degeneracy classes](https://doi.org/10.5281/zenodo.25042546). I also checked record metadata for [bi-cluster graphs](https://doi.org/10.5281/zenodo.25422373) and [split graphs](https://doi.org/10.5281/zenodo.25423106). These are reports of special-class results. I did not independently certify them.

On 24 December 2026 I searched indexed web, GitHub and X pages, arXiv full-text retrieval and alphaXiv. I also screened the OpenAlex citing-work listings for [Chapuy et al.](https://api.openalex.org/works?filter=cites:W2006160791) and [Tuza](https://api.openalex.org/works?filter=cites:W1990901538), Semantic Scholar citations for Chapuy et al. and [DataCite titles containing Tuza](https://api.datacite.org/dois?query=titles.title:%22Tuza%22&page%5Bsize%5D=300). I found no earlier result giving the same general additive order or this precise triangle-independent bound. This is a bounded search. X and GitHub were searched through external indexes, which can miss posts, gists, branches and new material. Citation indexes disagree on coverage. I checked titles and abstracts to select leads, and did not read all citing papers in full. No priority claim follows.

Representative queries

```text
"Tuza" "fractional packing" "Chapuy" "logarithmic" triangles | transversal
"Tuza" "Ramsey" "fractional triangle" packing tight logarithm 2026
"triangle transversal" "fractional" "Krivelevich" stronger 2026 multigraph
"Packing triangles in weighted graphs" "Chapuy" Krivelevich arxiv thesis survey logarithmic improvement
"triangle-independent" "Tuza" "fractional" sharp coverings packing edge density
site:github.com "Tuza" "Krivelevich" "Chapuy" packing fractional
site:x.com Tuza fractional triangle packing logarithmic factor Krivelevich
site:mathoverflow.net Tuza "triangle" Ramsey transversal logarithmic
site:zenodo.org Tuza conjecture Chapuy fractional packing triangle
triangle free graph independence Alon Spencer "uniformly" neighborhood proof conditioning vertices available
"triangle packing" "Yuster" "Kahn" density "Tuza" fractional gap new bound linear
"Tuza" "logarithmic factor" Chapuy tightness improved transversals arxiv 2026
"Tuza" "triangle independent" "Erdős" Tuza gap packing GitHub
site:gist.github.com "Tuza" "fractional" graph logarithm bound Chapuy
site:github.com "Tuza" "triangle-free" "Chapuy" packing weighted logarithmic
site:x.com "Tuza" "fractional" triangle packing Ramsey
site:x.com "Krivelevich" "Chapuy" "Tuza" triangle packing
"Tuza's conjecture" "square root" "fractional" graph logarithmic
"Covering Triangles in Edge-Weighted Graphs" fractional Tuza
"Multi-transversals for Triangles" Tuza fractional logarithm 2020
"A stability theorem on fractional covering of triangles by edges"
"Resolving two problems on Tuza’s conjecture in dense graphs" fractional
"A tight fractional version of generalized Tuza" additive
"triangle independent" "triangle cover" "disjoint" lower bound trigraph minimum Erdős Liu 2026 density
"fractional triangle packing" "Chapuy" "transversal"
"Tuza" "triangle-independent" "density"
"Tuza" "Ramsey" "Krivelevich"
```

## Reviewed files

SHA-256 values identify the copies I reviewed on 24 December 2026.

These hashes refer to the original review inputs before attribution, review links and Markdown typesetting edits.

```text
e1383df352b96ed5dcc9ef956a50024793a1485b18acf06bdf5f3943a0f20ae8  ramsey.md
9f5184f246136ba8b5c8a53d313d0a870b0f50d824d78ea84c093224ff463104  density.md
4732f895e76dc8c191ba528f504e9828306493f837c02b2f458dba1091db3625  elementary.md
f917a3027279f6ab3311305fa6248f38be7ee59158c569c9cff1d456fffb1539  local-ramsey.md
```
