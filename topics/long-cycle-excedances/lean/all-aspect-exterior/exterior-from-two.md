# Ordered exterior roots from aspect two at intermediate sizes

Let $E_{n,k}$ count strict excedances of permutations of $n$ labels whose cycles have length at least $k$. For $1000\le n<10000$ and $2k\le n\le20k$, let $H=\lfloor7\sqrt n/20\rfloor$. Lean constructs $H$ strictly increasing positive moduli $f_i$, indexed from zero, satisfying

$$
E_{n,k}(-f_i)=0,\qquad (-1)^{i+2}E_{n+1,k}(-f_i)>0,\qquad
f_i<\exp\left(-\frac{\pi}{\tan((H+1)\pi/n)}\right).
$$

The theorem provides the ordered near-zero witnesses for the original consecutive polynomials. The middle witnesses, center sign, and full-degree root-list argument are separate parts of an interlacing proof. [Ordered theorem](IntermediateOrderedExterior.lean) · [Signed windows](IntermediateOriginalWindow.lean)

For $2k\le n\le4k$, write $v=\sqrt n$ and $z=\sqrt{k/n}$. Here $v\ge31$ and $1/2\le z\le\sqrt{1/2}$. Splitting at $z=7/10$ bounds the signed normalized increment relative to the original reference coefficient by $72/100$ at nearby ranks and $59/100$ at the central rank. The original lower bound on the signed increment stays at $-1/1000$. The modal binomial estimate uses $k\ge250$, which follows from $n\ge1000$ and $n\le4k$. For $4k\le n\le20k$ the earlier near-rank estimate still applies. [Near-rank proof](LowAspectRelativeStep.lean) · [Scalar arithmetic](../../color-load-bounds/LowAspectIncrementBudget.lean) · [Modal mass](../../color-load-bounds/IntermediateBinomialPeak.lean)

At a far rank $j>\sqrt n/2$, the offset $l=j-(h+1)$ first satisfies $l\ge4$ and $3h<7(l+1)$. The strict inequality preserves the integer bounds at the first two possible offsets. It gives $j\le4l$ and bounds the reciprocal of the original central coefficient by $7(l+1)/2$. The new near and central estimates leave the original tail budgets valid throughout the signed root window. [Far-rank proof](../../color-load-bounds/IntermediateFarColor.lean) · [Tail budgets](IntermediateTailSums.lean)

## Verification

The [checked source](https://github.com/ProgramComputer/open-math-research/commit/b0a4e9856a0affb0f3554e49d6686ee1dfc1e02e) exports `RepositoryQuotientAudit.original_intermediate_exterior_roots_from_two`. [The hosted audit](https://github.com/ProgramComputer/open-math-research/actions/runs/46921961730) compiled 77 repository modules, replayed 17 with Lean’s bundled checker, and checked 39 axiom reports. The terminal theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. All 77 logged source and staged-input hashes match the committed proof. The [retained log](https://github.com/ProgramComputer/open-math-research/actions/runs/46921961730/artifacts/15630625805) has SHA-256 `029a7feddb605414077af042f4aa5d66cc38b27fceffaf88d541d3e78119a3ef`.

The [expanded audit](https://github.com/ProgramComputer/open-math-research/actions/runs/46922816307) at `b12a3b3839dc3423854dcc845e62d2d87f051170` checked identical proof inputs, with 20 bundled replays and 53 axiom reports. The three added replays cover the modal binomial bound, the grid comparison, and the normalized coefficient step. Its [retained log](https://github.com/ProgramComputer/open-math-research/actions/runs/46922816307/artifacts/15630127609) has SHA-256 `fbdd8ac3685e8ab5ed3885af07a8e0d7ee2426eeac5cf7634a0c95f87ca5d9b5`. [Independent mathematical review](https://github.com/ProgramComputer/open-math-research/pull/370#pullrequestreview-6154683557)

The pins are Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, and Bowen Zuo's supplying project at `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`. Run from the repository root with the pinned tools on the path and a fresh output directory.

~~~sh
python3 -B topics/long-cycle-excedances/color-load-bounds/check-intermediate-windows.py --ordered --plan
python3 -Bu topics/long-cycle-excedances/color-load-bounds/check-intermediate-windows.py /tmp/exterior-from-two --ordered
~~~
