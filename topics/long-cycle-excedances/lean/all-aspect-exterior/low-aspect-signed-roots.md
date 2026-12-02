# Exterior roots at small aspect and intermediate size

Let $E_{n,k}$ be the strict-excedance polynomial of permutations of $n$ labels with every cycle of length at least $k$. Suppose $3300\le n<10000$, $1500\le k$, and $2k\le n\le4k$. Write $H=\lfloor7\sqrt n/20\rfloor$. Lean constructs $H$ strictly increasing positive numbers $f_i$, indexed from zero, satisfying

$$
E_{n,k}(-f_i)=0,\qquad (-1)^{i+2}E_{n+1,k}(-f_i)>0,\qquad f_i<\exp\left(-\frac{\pi}{\tan((H+1)\pi/n)}\right).
$$

The theorem supplies the exterior witnesses used in the degree argument. Complete interlacing also requires the interior roots and the join at the first angular sample. The same theorem retains the earlier exterior range $1000\le n<10000$, $4k\le n\le20k$. [Original ordered-witness theorem](IntermediateOrderedExterior.lean) · [Individual signed windows](IntermediateOriginalWindow.lean)

## Why the bounds reach 3,300

Set $v=\sqrt n$ and $z=\sqrt{k/n}$. Then $v\ge57$ and $1/2\le z\le\sqrt{1/2}$. The coefficient-increment comparison splits at $z=7/10$. Below it, $z^2\le49/100$. Above it, $z\le70711/100000$ and $(57/100)/z\le57/70$. Applying each set of bounds to both factors of the same product gives a near-rank increment allowance of $67/100$ of the original reference coefficient. At a central rank, $57/100$ suffices. [Rational estimates](../../color-load-bounds/LowAspectIncrementBudget.lean) · [Original coefficient comparison](LowAspectRelativeStep.lean)

Beyond the near ranks the offset $l=j-(h+1)$ is at least eight. The proof bounds $j$ by $4l$ and the reciprocal central coefficient by $7(l+1)/2$. These estimates control the absolute successor increment and leave the shifted polynomial with strict sign throughout each selected root window. [Far ranks](../../color-load-bounds/IntermediateFarColor.lean) · [Root-window argument](IntermediateSignedWindow.lean)

## Formal verification

The result has 🟩 Full · Lean 4 coverage for the stated exterior witnesses. All-cutoff interlacing has 🟨 Partial · Lean 4 coverage on the research branch.

The hosted check compiled 77 tracked modules, replayed 17 with Lean’s bundled checker, and audited 32 named declarations. The terminal declaration is `RepositoryQuotientAudit.original_exterior_roots_on_extended_ranges`. Its axiom report lists `propext`, `Classical.choice` and `Quot.sound`. A separate comparison reproduced all 77 original and staged source hashes. The tested commit is `8bee6a2f4c7eaf1b19c099f1a4a91bcdad6336a3`. The retained log has SHA-256 `aac56a720a8ffcd63c858527857bd789a329bfec045202ef085d14a76b09eef7`. [Pinned audit](https://github.com/ProgramComputer/open-math-research/actions/runs/46919362219) · [Retained log](https://github.com/ProgramComputer/open-math-research/actions/runs/46919362219/artifacts/15627876731)

The pin is Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, and Bowen Zuo’s supplying project at `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`. With the pinned Lean and Lake on the path, run the following from the repository root with a fresh destination.

~~~sh
python3 -Bu topics/long-cycle-excedances/color-load-bounds/check-intermediate-windows.py /tmp/low-aspect-exterior --ordered
~~~

An independent agent reconstructed all four scalar allowances and tested the first far offset. At $(n,k,h,j)=(3300,1650,20,29)$ it identified an erroneous numerator of 79 in the initial draft. The corrected proof uses the original coefficient numerator of 99 throughout, and the reviewer rechecked the bound. [Initial review](https://github.com/ProgramComputer/open-math-research/pull/367#pullrequestreview-6154250768) · [Correction and recheck](https://github.com/ProgramComputer/open-math-research/pull/367#issuecomment-7351003251)
