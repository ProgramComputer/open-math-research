# Independent manuscript review, 30 December 2026

**Pass for correctness and graduate readability.** This was a fresh agent-assisted reading of the standalone manuscript. I read neither the formal sources nor other reviews. I found no substantive gap in either assertion of Theorem 1. I did not audit the Lean build, computational tests or priority.

## Attribution and scope

**Coordinator correction, 30 December 2026.** The following paragraph records the initial review. Its references to Condition 3 and Theorems 10 and 24 were mistaken. The corrected source comparison uses [Theorem 23](https://papers.tinbergen.nl/10036.pdf#page=25), [Theorem 14 and Corollary 15](https://papers.tinbergen.nl/10036.pdf#page=20) and credits the [reset case](https://papers.tinbergen.nl/10036.pdf#page=28). See the [literature record](literature.md).

I compared the model and both conclusions with Dinard van der Laan’s [23 March 2010 discussion paper](https://papers.tinbergen.nl/10036.pdf), using printed pages (add two for PDF page numbers). Equations (1), (9) and (16), Definition 27, equation (28), Definition 35 and Condition 36 agree with the objective, strict discrepancy, indexing and tie conventions here. The column-minimum argument verifies Condition 3 for Theorems 10 and 24. Those results supply existence and stationary optimality. Theorem 33 supplies the order argument. Theorem 38 assumes nonnegative slopes below one and Condition 36, with a composition inequality for its regularity assertion. Section 7.1 discusses weakening assumptions. The manuscript correctly presents strict absolute contraction as its own extension and proves the threshold condition. It makes no claim to identify the particular nine-step optimizer in the [journal abstract](https://doi.org/10.1017/S0269964811000039).

## Proof and exposition

- The finite-prefix estimate applies pathwise before taking expectations. The normalization accounts for reversed fixed points and starts outside the normalized unit interval. Equation (6) gives nonnegativity of the cycle statistic for either sign. The reduction to pure rules for $\lambda\le0$ precedes all upper-bound comparisons. Swapping labels preserves the sign.
- For two nonpositive slopes the invariant interval and both bounds on $S$ give the alternating comparison. In Lemma 5 the denominator is positive, the numerator factor is at least $(1+a)^2$, and $c\le0$ gives the required direction, including the reset case. The two crossing bounds in (10) enforce the chosen gap even for $L=1$. Example 7 usefully distinguishes optimal density from optimality at a prescribed density.
- For positive slopes the convex cost is **subtracted** in (13). Integer interpolation and strict block discrepancy give every required average, with uniform truncation error. The cutoff proof treats equality at rational phases. Opposite actions reverse order in the trapping interval. The residue argument removes the finitely many exceptional rational blocks. These steps justify one threshold for all starts without assuming contraction of the discontinuous policy.
- The roadmap, worked examples and separation of schedule selection from threshold implementation make the argument accessible. One optional edit in §1.2 would make the sign visible earlier. Write that the statistic is a constant minus a positively weighted sum of convex costs. Equations (11)–(13) and the proof already have the correct sign.

## Reproduction

In the manuscript directory run the commands below. I inspected all 12 rendered pages and found no clipping, missing symbols or unresolved references.

```sh
shasum -a 256 paper.tex paper.pdf
pdftoppm -scale-to 855 -png paper.pdf /tmp/regular-review
```

```
2cd5db922b1190642cdabcb6b30f13a0a60a7582b2007a1c33bf2e14f5ab0ff8  paper.tex
3b20fe0b39d5d0dccd3222b8b88d3070d0dc64c3a2e96b044c3814a810dcbc92  paper.pdf
```

# Manuscript review addendum, 30 December 2026

**Pass.** I rechecked §1.2 and the formal verification section in the TeX and rendered PDF (pp. 2–3 and 11–12). The subtraction in the roadmap now matches (13). At fixed counts the convex costs have positive weights and balancing minimizes their sum, thereby maximizing the statistic. This resolves my earlier suggestion.

The finite bounds give convergence of the selected word from every initial law by taking $v=w$ in the upper bound. For any proposed eventual lower bound $L>V$ of a competing word, choose $0<\varepsilon<(L-V)/2$. Once $C/N<\varepsilon$, its average is strictly below $V+2\varepsilon<L$. Thus every deterministic competitor has limit inferior at most $V$, attained by the selected word. The scope is clear. The stationary threshold and randomized-policy argument remain outside the reported formal claim. This agent-assisted reading checks the presentation and deduction only. I did not inspect Lean sources or replay proofs.

Reviewed files, using `shasum -a 256 paper.tex paper.pdf` in the manuscript directory.

```
0194e3096248f9b5571b28354da7198fd69fc25ea9efd9bf34f2c2fb6a08e3bc  paper.tex
99f627e915cc0b0516204b8a887d780e914886205d07fa1e534cfc2bf8adb1fe  paper.pdf
```

## Source and scope review, 30 December 2026

**Pass.** This independent agent-assisted follow-up checked the revised manuscript, PDF, topic README and literature comparison. The earlier attribution and scope objections are resolved.

In van der Laan’s [23 March 2010 discussion paper](https://papers.tinbergen.nl/10036.pdf#page=25), Theorem 23 applies with a one-step Dobrushin bound. [Theorem 14 and Corollary 15](https://papers.tinbergen.nl/10036.pdf#page=20) then give a common optimal word. Theorem 10 evaluates periodic policies. The revision credits [Theorem 25](https://papers.tinbergen.nl/10036.pdf#page=28) for the reset case and correctly states the additional hypotheses of [Theorem 38](https://papers.tinbergen.nl/10036.pdf#page=39), including the order of composition. It distinguishes the extension in #994 from the nine-step example. The README states existence without claiming uniqueness.

The citations to [Altman, Gaujal and Hordijk](https://www-sop.inria.fr/members/Eitan.Altman/PAPERS/bookmm.pdf#page=33) now match their 4 August 2003 manuscript, §1.3, Definition 2 and Theorems 6–7. I also checked the cited results on threshold itineraries and reset rewards against the linked source texts. This review addresses attribution and scope only. It establishes no priority claim and includes no kernel replay.

I recorded the reviewed files with `shasum -a 256 paper.tex paper.pdf`.

```
979c7c64fd4c1f3843033cac1f9171a1b3e784c82197d9494a8ee4c0affc5fbb  paper.tex
83d4a5b0caaceed89f0cf934148904d823650f414c01e7b6a6772c05f80f0c7b  paper.pdf
```
