# A short consequence of the book exchanges shared by Ruilin Shi

24 December 2026. Independent agent-assisted review of a specified part of the working paper shared by Ruilin Shi, [*Triangle packing and covering. Simultaneous choices in the book-exchange argument*](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.pdf), working paper dated 12 December 2026, [commit 1a37944d654785dbfb68e5c51976d264e706f6dd](https://github.com/shiruilin2026/tuza-conjecture/commit/1a37944d654785dbfb68e5c51976d264e706f6dd).

## Scope and verdict

I found no gap in the two early estimates checked below. **Sections 1–2 and the initial deterministic cover in Section 10 imply $5\tau(G)\le13\nu(G)$ for every finite simple graph.** The coefficient $13/5$ is a short deduction from the constructions in the working paper. Shi [credits the score, initial cover and vertex coloring to earlier notes](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L90), including [an unpublished draft dated 11 December 2026 with 13/5 in its title](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L7962-L7963). I did not check that draft and make no claim of priority. It is weaker than [Shi’s Theorem 41, source lines 4522–4541](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L4522-L4541), which proposes $3462/1411$. For the full theorem the status remains **external proof reported, independent check pending**. Neither estimate settles [Tuza’s factor-two conjecture](https://doi.org/10.1007/BF01787705). No Lean or Rocq coverage is claimed for this review.

I checked the hypotheses and constructions in the indicated source passages and separately replayed the finite calculations. The argument uses just one optimizing family, with the normalization made before counting $D$. It does not need the later classifications of singles, the transfer estimates, the improved residual bound, or the sparse companion paper.

## Exact deduction

Use Shi’s notation $n=\nu(G)$ for the maximum number of edge-disjoint triangles and $t=\tau(G)$ for the minimum number of edges meeting every triangle. A family has $p$ groups, of which $a$ are two-page books and $p-a$ are single triangles. The supports of different groups are edge-disjoint. A book has a base and four spokes. Its two tips form the closing edge if that edge exists. Maximize $3p+a$ and, among maximizers, minimize $p$. Taking one triangle per group shows $d=n-p\ge0$. After normalization $D$ counts the distinct existing closings outside the union of the single edges and the bases.

The [cut estimate, lines 143–148 and 231–249](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L231-L249) and the [deterministic cover, lines 1551–1560](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L1551-L1560) give

$$
2t\le5p+a-D,\qquad t\le3p-2a+D+9d .
$$

Twice the first inequality plus the second gives

$$
5t\le13p-D+9d=13n-D-4d\le13n.
$$

Both inequalities hold also for an empty triangle family. No limiting argument or rounding assumption is used.

## Structural checks

### Blocks and contacts

[Lines 92–142](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L92-L142). Add each distinct closing outside the support union to one book with that closing. The resulting complete four-vertex blocks are edge-disjoint from each other and every remaining support. Each has a book avoiding any one prescribed edge. A face opposite a vertex avoids every edge at that vertex for a cost of one score point. The remaining books are ordinary.

In the full coloring an input is the closing of an ordinary book on an ordinary spoke or in a block. Choose one source per input and release its base. A source and its target cannot share three vertices, since both would use at least two of the three edges on those vertices. Thus the target misses both endpoints of the source base. Rotating the source onto the input frees its base. If needed, the target can give up one point to avoid an input.

For a triangle outside the blocks and avoiding compulsory bases, orient each touched block away from its edge in the triangle. Zero remaining support edges allow insertion. A sole support edge allows an attachment to a single, a page deletion at an ordinary spoke, or the rotation just described at a released base. The target is untouched by this triangle. All three cases increase the score. Thus at least two edges are blue. With one red edge, the blue edges must come from distinct groups. A pair from the same page would give that page, and two incident spokes from distinct pages would make their third edge an ordinary closing, which is never red in the full coloring.

### The structure of a transversal at one single

[Lines 150–171](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L150-L171). The exterior red edges are individual classes and each block contributes one class. Two contacts on different edges of a single with the same tip must have the same red edge, since otherwise two red edges and the remaining single edge contradict the preceding triangle condition. Distinct classes on all three single edges therefore give three disjoint contacts.

Two ordinary books cannot supply both blue edges of a contact. Ordinarily one can free those edges at a cost of at most two for an insertion worth three. The only obstruction is two released bases with a common target that cannot avoid both inputs in one page or face. Because the bases meet, the inputs have disjoint endpoints or there would be a repeated spoke. The five-triangle exchange at line 163 gains three. The two alternatives at line 169 show that a base contact cannot target a block meeting the single. The possible additional red block can independently omit the used red edge.

[Lines 173–189](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L173-L189). For three distinct partners, $k$ of them books and $b$ used on bases, the planned gain before target adjustments is $k+b$. At a target with requests on one ordinary page or in a block star, one point suffices except for a spoke partner, which can require two. A rotated partner can retain its face at the endpoint in the single because the incoming spokes avoid the single. Its new closing is distinct from every other request. These conditions ensure simultaneous compatibility even if targets form a cycle. With $j$ targeted spoke partners the gain is at least $k-j$, positive when $k>0$. When $k=0$ there is a score tie with fewer groups, exactly where the secondary optimization is used.

A target requiring deletion consumes at least two requests. For three book partners the remaining costs are bounded by four when $b=2$ and five when $b=3$, both strictly below the planned gain. With a repeated partner, a repeated single can be discarded and a repeated book can supply at least one point using a compatible page. If the third partner is used on a base, discarding the repeated partner and rotating the third yields at least twelve against at most eleven. No group can supply all three contacts, which require three distinct tips and at least two vertices in the single.

[Lines 191–207](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L191-L207). The remaining case has two base partners with a common target. A common endpoint in the single is excluded by the six-triangle exchange. Adjacent inputs on different pages of an ordinary target are excluded by the two table rows. I checked both rows also with $w=b$, the allowed identification with a target vertex. The red edges can be freed independently because their classes are different. Thus the two bases have different endpoints in the single and opposite inputs at their target. The third contact uses a single partner.

### Simultaneous assignment

[Lines 209–229](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L209-L229). Suppose the contact $uvw$ is the exceptional single-partner contact in transversals at both $uvx$ and $uwy$. The source pairs have no common book. A common base away from $u$ would have to be $xy$, requiring $uy$ or $vy$ red, and each pair has at most one base through $u$. Opposite-input pairing is a matching.

For the four choices of one other contact at each single, the pair on $ux,uy$ may conflict through $u$. The only other possible shared edge is $xy$ on the pair $vx,wy$. A common red block away from $u$ must contain $xy$, since $vy,wx$ cannot be block edges and use of $vw$ repeats the class of the common contact. Such a block appears at most once per side. If $xy$ itself is shared, a block containing it already accounts for that same choice. Thus there is at most one additional forbidden choice.

For a common ordinary target, if both same-page choices are forbidden, the choice on $ux,uy$ cannot share an edge. Its different inputs meet, so its source bases cannot share an endpoint. Its only possible conflict is two red edges through $u$ in one block. Taking the face away from $u$ costs one point, leaving one for the common target. With separate targets, a block target receiving the other side’s red edge can avoid both requests with one face. Its opposite input is nonred, so that red edge must meet its own input. If an ordinary target is the other rotated source, keep its rotated face at the endpoint off the incoming spoke. The two rotations introduce distinct inputs and the three new singles avoid them. In all cases the insertions gain three at cost at most two. Thus no contact is exceptional at both ends.

### The cut and normalization

[Lines 231–249](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L231-L249). Delete the exceptional incidences. Every contact still has an incident single. At each single the three edges on the left and red classes on the right admit no matching saturating the left side. Hall’s theorem gives a left subset of size $j$ with at most $j-1$ neighbors. Its neighbors and the other $3-j$ left vertices cover the incidences with at most two choices.

Under independent fair bits each left choice or exterior red class costs at most $1/2$ in expectation. At a block class the shared vertex has at least two of its three block neighbors in its color with probability $1/2$. This is necessary for a missing noncrossing red edge there. Each of the two relevant single edges crosses with conditional probability $1/2$, because its other endpoint is outside the block. Hence a block class also costs at most $1/2$. Every missed contact is covered, since a contact can need attention only when both blue edges cross and the noncrossing red edge is unpaid.

An inputless block has expected cost $5/2$ by the fair choice of either all noncrossing edges or a face-covering opposite pair. With inputs, all noncrossing edges cost three in expectation. Each released base saves $1/2$. Reorient each block with inputs so one input lies in the core as its book base. The block edge sets and the ordinary books do not change. In each such block its own closing contributes at most one further edge beyond the inputs, offset by the input moved into the core. Thus $D$ is at most the number of inputs plus the number of inputless blocks. The cost is at most $5/2$ per single and three per book less $D/2$, which is the cut inequality above.

### The residual cover

[Lines 1551–1560](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L1551-L1560). Choose a maximal collection of triangles on spokes of three ordinary books with disjoint sets of books. Each replaces three books by itself and three retained pages as singles, retaining the score and adding one group. Their number is therefore at most $d$. Buying the triangle and the two spokes of each retained page costs nine. A missed triangle in this class would meet a modified book but avoid all new single edges. It could be added after dropping pages of at most two untouched books, improving the score.

The core and the $D$ closing edges cover all triangles within a book’s four vertices. For the remaining triangles, an exterior edge would require a contact through a single, already covered. Any block edge could be freed by reorientation, leaving at most two spokes to free before insertion, again a strict score increase. Thus the additional $9d$ edges suffice. This proves the deterministic inequality for the same family as the cut.

## Reproduction and limits

Use Python 3 with assertions enabled. Run the [short independent arithmetic check](verify_shi_short.py).

```sh
python3 -B verify_shi_short.py
```

It checks eight local support exchanges, the finite partner costs, block probabilities, and the final identity on all five coordinate vectors. All assertions passed. The script does not prove that a general graph meets the hypotheses of each exchange. The preceding argument checks those points on paper.

I also checked the SHA-256 digests of Shi’s source and [ledger](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/core/ledger.py) against the [pinned manifest](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/SHA256SUMS). The digests were `bee4c0bb12fabf03b57e786749bba19d2009fa44fa48d36ec6704bdc34da438a` and `7acc9b2d46d6f204606b0ab7318f693cb602776e85c63ae40e4a6b8c9337ccc0`. Running `python3 -B ledger.py` on the isolated copy passed through $3462/1411$. That result checks the arithmetic of the ledger, conditional on the later structural estimates. This review does not validate those estimates.
