# Blind review of the Worst Fit competitive ratio

29 December 2026. Independent agent-assisted mathematical and readability review. I read the anonymized statement, manuscript, PDF and test program, then checked the primary sources. I did not consult repository activity, other verdicts or a formal proof. The reviewed LaTeX source has SHA-256 digest `106692cbf0325b913640c0ba3d381a9fdbf78ab79b3e54f69a87d96aa6bcd462`.

## Verdict

**Pass for both conjectures in the fixed-order online model.** The proof gives $2m\le 3n$ even if the comparison packing skips some items, where $m$ counts its bins and $n$ counts those of Worst Fit on the entire input. The repeated family gives equality without skips on arbitrarily large inputs using only sizes up to $1/2$. This proves the strict and additive-constant ratios are both $3/2$. I found no mathematical gap. The packet makes no Lean or Rocq claim, and this review confers no formal verification status.

## Primary sources and scope

* Boyar, Kohrt, Larsen, Pedersen and Wøhlk, [The Lazy Bin Packing Problem, 27 February 2004, §4, Conjecture 9, p. 11](https://math.haifa.ac.il/lea/seminar/lazybp.pdf#page=11). Pages 2–3 specify online processing, the strict quotient and the least-volume feasible bin. The introduction includes size one but §2 writes $0<s_i<1$. The upper bound covers both conventions and the lower bound avoids size one. The older text calls the comparator optimal offline. Its §4 examples use the input order and the subsequent journal manuscript explicitly fixes that order. The proof addresses this online comparison. It does not address a separate optimum allowed to reorder.
* Boyar, Epstein, Favrholdt, Kohrt, Larsen, Pedersen and Wøhlk, [The maximum resource bin packing problem, Theoretical Computer Science 362 (2006), 127–139](https://doi.org/10.1016/j.tcs.2006.06.001), [authors’ manuscript, §4, Conjecture 12, p. 14](https://imada.sdu.dk/~kslarsen/Papers/Resources/BEFKLPW06j/paper.pdf#page=14). Constraint 2 on p. 3 and the opening of §4 on p. 10 require both parties to use the given order and prohibit a new bin when any used bin fits the item. The general discussion of Constraint 1 for offline packing on p. 5 does not override that explicit online rule. Pages 5–6 specify $0<s_i\le1$, the additive constant and Worst Fit. Theorems 6, 7, 10 and 11 support the contextual comparisons. The deterministic lower bound in Theorem 7 suffices for the title’s optimality claim. The proof does not assert randomized optimality.
* I verified the journal metadata through the DOI's CSL JSON response and the [preliminary FCT 2005 version](https://doi.org/10.1007/11537311_35) through Springer. Statement numbering and locations above refer to the two public manuscripts. I could not inspect the typeset journal body.

## Mathematical check

1. **Cut.** In a shortest failing history, dropping a final nonopener preserves $m$ and cannot increase $n$. At the last failure of (1), all existing Worst Fit loads exceed the current $a$. Using one would leave them all above the next $a$, contradicting last failure unless the item is final. A final opener has $1-x\le a$, so it could not fit such a bin. Thereafter every minimum before an item is in a suffix bin, and a failure to fit the minimum forces an opening in either replay. On the comparison side, erase placements in earlier bins by skipping just those items. Forced openings remain forced and placements in surviving bins see their original loads. Both counts split exactly. The cut comes after a nonempty prefix and before a nonempty suffix.
2. **Scale.** Starting after the last comparison opener at most $1/3$ leaves $a<2/3$. Finitely many positive margins allow a single $\varepsilon$ satisfying all three bounds. Removing the current opener strictly lowers the scale only when $x<1/2$ and $t=1-x+\varepsilon$. Every old comparison bin then exceeds $t$, so its gradual credit remains one. With no scale change an insertion can gain at most $\min(1,x/(2t-1))$. Clipping the affine function preserves monotonicity and its symmetry about $(1/2,1/2)$. Each pair of Worst Fit loads sums to more than one at the later opening and ever after. Thus at most one is below $1/2$, and it must receive any item causing a scale decrease.
3. **Initialization.** At a small opener $y$ all $k$ earlier comparison loads exceed $1-y$ and $y<1-t$. A light Worst Fit load, if present, received $y$ and is at least $y$. Thus $C=2k+1$ and each Worst Fit bin contributes at least one. This handles $k=0$. For $k\ge1$, expanding (6) gives $3V>C$ because $(k-1)(1-3y)\ge0$. At $u=1/2$ the contribution is $3/2$ and the linear slope exceeds three. An under-half load paired with a second load at most $t$ lies on the linear interval with its partner, and their combined contribution exceeds three times their combined volume. Otherwise the other $r-1$ bins each contribute three, and the integer $C<3(r-1)+3/2$ is at most $3(r-1)+1$. When all loads exceed $t$ the bound is strict.
4. **Transitions.** A new Worst Fit bin pays for its comparison opener. If its load $x<1-s$, the old scale was at least $1-x+\varepsilon>s$, so the unique deficient comparison bin is the new one. An equally small nonopener can open a Worst Fit bin only at the empty start, where the comparator skips. In the presence of an old light bin $u$, a Worst Fit opening requires $x>1-u>t$. Its three units cover the new comparison bin or an insertion and any one-unit loss on the light bin. At a middle load an ordinary step gains the linear increment or at least one, and an opener forces the new load above $2/3$. Its gradual credit satisfies $F_s(x)\le F_t(x)\le1-F_t(u)$ by scale monotonicity and fit. At a light load an opener can fit only if every old comparison bin has full credit, making the prior Worst Fit contribution zero. If the result is still light, the new comparison load $x\le u+x$ is its only exception. For a nonopener, an old exception $v\le u$ can gain at most $F_t(u+x)$. It stays below the lower threshold if the updated bin stays light. Skipping or adding elsewhere leaves that exception unchanged. Untouched loads at least $1/2$ never lose value, and at fixed scale the preceding cases account for any loss below $1/2$. This checks both induction assertions including the closed endpoints of the linear interval.
5. **Rounding.** The last comparison opening at most $1/2$ forces all prior loads above $s=1/2+\varepsilon$, and later openers start higher. Hence $2m-1\le C\le W\le3n$. Failure of $2m\le3n$ forces equality throughout because both outer terms are integers. Then a single comparison bin has zero gradual credit and every Worst Fit load exceeds $s$. For a final $x>1/2$, the pre-step scale is also $s$ and the deficient comparison bin already exists. An insertion would use a light bin whose exception also fits $x$, impossible. Opening gains three against two and leaves old contributions unchanged. For $x\le1/3$, strict initialization suffices. In the remaining range the final bin of zero gradual credit must be the new one. Worst Fit must insert into $u\le1-x<t$, increasing its contribution from strictly below two to three against an increase of one. In particular $x=1/2$ already precludes zero gradual credit. All equality cases fail.
6. **Sharpness.** [Lemma 8 of the authors’ manuscript, p. 11](https://imada.sdu.dk/~kslarsen/Papers/Resources/BEFKLPW06j/paper.pdf#page=11) contains the branch used here. Worst Fit ends with two full bins regardless of the tie. The other packing reaches two loads $1/2+2d$ before $1/2-d$ forces a third bin. That bin ends at $1-4d\ge1/2+2d$ because $6d\le1/2$. All earlier blocks leave less space than the smallest intended opener. Thus after $r$ blocks any additive bound requires $(3-2c)r\le b$, impossible for fixed $b$ and $c<3/2$. This also proves strict sharpness.

## Readability

**Pass with minor editorial suggestions.** The truck example and roadmap explain the obstacle before the weights appear. The example at scale $3/5$, numbered lemmas and case headings make the proof independently readable. I inspected all six rendered pages and found no clipped material or unresolved references.

* Say “at each comparison opening” when choosing $\varepsilon$. The margin is guaranteed for the comparison packing’s own openers. State that the positive lift keeps an exact fit $u=1-x$ strictly below $t$ in the final step. This explains the choice in addition to keeping the denominator positive.
* Before (4), explain why the light contribution switches. An opener fitting a light bin needs at least one unit of unused budget. An exceptional comparison load prevents that opener, so the light bin can safely carry one unit. Clarify that $H_t$ depends on the current comparison loads as well as $u$.
* Tighten the sharpness citation to Lemma 8, p. 11. Page 12 continues Lemma 9. The 2004 size endpoint discrepancy is harmless and could be acknowledged in a short source note.

## Reproduction

Use Python with assertions enabled. I ran Python 3.13.5. The packet's `python3 check.py` reported 21,288 exhaustive histories, 2,000 seeded histories, 24,861 cuts, 41,658 pieces, 9,788 small starts, 15,570 light states and a 40-to-60 bin count on twenty blocks.

Run `python3 independent.py` beside this report for the separate standard-library search. It keeps the minimum slack $3n-2m$ for each pair of sorted nonfull load multisets. Future actions and slack changes depend only on this pair and the next item. Full bins can never be reused. The search includes all legal choices and skips, merging equivalent histories.

| Size grid | Maximum length | Transitions | States at final length |
| --- | ---: | ---: | ---: |
| Sixths | 10 | 166,052 | 7,206 |
| Ninths | 7 | 416,920 | 31,419 |
| Twelfths | 6 | 752,947 | 70,756 |

No negative slack occurred. The same script independently tested 84,895 local transitions with up to two old comparison bins on the eighteenths grid and $\varepsilon=1/36$, including 1,245 scale decreases and 47,770 old light loads. It verified eight repeated blocks at 784 rational parameter pairs. These finite checks illustrate the universal argument.

For the rendering check I copied the anonymous source to an empty directory and ran `tectonic --only-cached --keep-logs paper.tex` using Tectonic 0.17.0 and a preloaded bundle. No overfull boxes or unresolved references appeared in the log. I ran `pdftoppm -scale-to 980 -png` on both PDFs with separate output prefixes. Each of the six page images matched its counterpart byte for byte.

## Disposition of the manuscript review

ProgramComputer with Codex, 29 December 2026 UTC. We now specify the comparison openings when taking the margin, explain strictness at an exact fit and motivate the light-bin value before (4). Section 1 explains the two conventions on unit items. Section 5 cites the exact page of the lower-bound construction. Section 6 describes the formal induction and credits. The coordinator reran both scripts, rebuilt the six-page paper and inspected all six pages. The programs reproduced the counts above. The supplementary FCT citation uses its printed DOI, checked against Crossref, since the DOI redirect to the publisher led to a non-HTTPS address. The journal DOI and both authors’ manuscripts passed the automated link check.

## Worst Fit formal statement and manuscript scope

29 December 2026. Independent agent-assisted follow-up, after recording the blind mathematical verdict. I read all thirteen supplied Lean files, the revised manuscript and the supplied export summary and statement log. I did not build Lean or replay the export. The build and independent kernel checks are separate work by the verifier.

**Verdict. Full statement coverage for both competitive ratios.** `WorstFit.resolution : WorstFit.Claim` gives the universal upper bound with zero additive constant and the failure of every smaller coefficient with every fixed additive constant. These are the defining upper and lower assertions of the two conjectures. I found no missing input case or hypothesis. The formal claim uses inequalities over legal runs, so it needs no separate numerical definition of an infimum or implementation of an optimizer.

### Definitions and primary sources

I compared `PackingClaim.lean` with Boyar et al., [The Lazy Bin Packing Problem, 27 February 2004, pp. 2–3 and §4, Conjecture 9, p. 11](https://math.haifa.ac.il/lea/seminar/lazybp.pdf#page=11), and [The maximum resource bin packing problem, 2006](https://doi.org/10.1016/j.tcs.2006.06.001), [authors’ manuscript, Constraint 2, pp. 3 and 5–6, §4, pp. 10–11 and Conjecture 12, p. 14](https://imada.sdu.dk/~kslarsen/Papers/Resources/BEFKLPW06j/paper.pdf#page=14). The first source defines the strict ratio. The second allows one common additive constant and explicitly requires the informed optimum to keep the same input order.

* `Bins` is a multiset of real loads. Its cardinality counts repeated loads separately. `Packs` starts from the empty multiset in both clauses of `Claim`. Each constructor for a nonempty list processes its head exactly once and recurses on its tail. Both runs read the same list. No move discards an item, closes a bin, reorders input or repacks earlier items.
* `Step.start` requires $u+x>1$ for every old load $u$. `Step.add` replaces one occurrence of $u$ by $u+x\le1$. Exact fits block an opening. The size hypotheses and the empty start ensure that every load is positive and at most one. With the flag false one may choose any feasible bin. With the flag true one must choose a global minimum. If any bin fits, a minimum fits, so this agrees with the source's least-loaded feasible bin.
* Every finite valid input admits both runs by taking a minimum when possible and opening otherwise. The Worst Fit multiset after each item is unique because ties replace an occurrence of the same load. Thus a lower-bound witness for one Worst Fit run applies to every tie convention. The number of comparison bins has a maximum because the possible counts form a nonempty subset of the integers from zero to the input length. Keeping only loads loses no choices since the legal moves depend only on loads and the current size.

### Both directions

1. `upper` quantifies over all finite lists of real sizes in $(0,1]$ and all such pairs of complete runs. For their final multisets it gives $2|C|\le3|W|$. Taking a maximizing comparison run gives the strict bound. The same result with $b=0$ gives the additive bound. It also holds for all sizes restricted to $(0,1/2]$.
2. For every real $c<3/2$ and every real $b$, the second conjunct gives a common input with sizes in $(0,1/2]$ and a legal comparison count $|C|>c|W|+b$. The optimum is at least this large. This rules out each smaller additive coefficient, and $b=0$ alone rules out every smaller strict coefficient. For the strict quotient the witness with $b=0$ is necessarily nonempty. Even if an input definition excludes the empty list, one can take $\max(b,0)$ in the additive clause. The lower bound covers either size-one convention in the 2004 source.
3. `Block.lean` uses the first branch of [Lemma 8, p. 11](https://imada.sdu.dk/~kslarsen/Papers/Resources/BEFKLPW06j/paper.pdf#page=11) with $d=1/16$. In sixteenths the two new Worst Fit loads end at 16 each, and the comparison loads end at 10, 10 and 12. Earlier comparison bins have at most six units of free space and new openings use eight or seven units. `family` concatenates legal blocks with counts $2n$ and $3n$. In `resolution`, choosing $n>b/(3-2c)$ proves the strict violation even when $b$ is arbitrary. This construction proves the sharp coefficient without needing a separate lower-bound theorem for other algorithms.

### Revised manuscript

All substantive editorial requests from the blind review are addressed. The revised paper notes the 2004 endpoint discrepancy, specifies comparison openings, explains both uses of the positive lift and the light-bin reserve, and corrects the location of Lemma 8. All six revised PDF pages were legible on inspection.

The formal discussion in §6 correctly distinguishes the inductive proof from the written proof. `State` maintains both the prefix bound and `Account` for every admissible scale. The active submultiset is existential for each scale. `resetAccount` can mark all existing comparison bins paid when the Worst Fit loads exceed that scale. `followAdd` projects a placement in a paid bin to a skip only within the accounting. `Packs` still requires the actual placement. The stronger written lemma with arbitrary comparator skips is outside the exported statement, as the revised manuscript explains. Neither original conjecture requires it. The contextual lower bound for all deterministic methods remains a cited result.

One optional clarification in §6 would replace “compares arbitrary legal packings” with “compares a Worst Fit run with any legal packing.” The theorem and the paper’s main statement already make this restriction clear.

### Evidence and limits

The supplied `summary.json` identifies Lean 4.37.1, lean4export 3.1.0, 8,718 reachable declarations, the type `WorstFit.resolution : WorstFit.Claim` and the axioms `Classical.choice`, `Quot.sound` and `propext`. The supplied `statement.log` reports an exact statement prefix match. These are observations about the provided records. My independent check concerns the meaning of the definitions and theorem, and the agreement of the manuscript with them.

SHA-256 digests identify the reviewed inputs.

| Input | Digest |
| --- | --- |
| `PackingClaim.lean` | `43de96c1c2d268382efd5e88ff080babeb5c59a2e4010e1ad7afb9c0864263d3` |
| `Resolution.lean` | `c15e17cd86ecfa7b7fde4878978533feac93d007743bc9fa4b6518c2b04c5a67` |
| Revised `paper.tex` | `c31c8102c3010b83d258168e60c0a085f5c3fef63f9a8df741f382b9f6e5aeea` |

## Final wording

The coordinator applied the optional clarification in §6 after this review. The source digest above identifies the text before that edit. The Lean files are unchanged.
