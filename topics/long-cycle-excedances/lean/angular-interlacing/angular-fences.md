# Angular placement for the intermediate dyadic brackets

For the 540,468 archived gaps with $251\le n<1000$, $8\le k$ and $4k\le n<20k$, there are 12,795 distinct reduced fractions among $j/n$ and $(j+1)/n$. The placement problem is to put each dyadic bracket strictly between the two angular samples. The checked Lean statement bounds the actual exponential at every fraction in the generated table. A second checked theorem translates two such bounds to an original phase cell given its integer index and endpoint comparisons. The extraction of the extremal dyadics over all archived gaps is checked in Python. Formal use of the comparisons and polynomial signs for every original row remains open. [Original conjecture and proof](../../all-cutoffs/README.md) · [Literal phase-cell criterion](mixed-windows.md)

Write $H(t)=\pi\cos(\pi t)/\sin(\pi t)$. On the entire interval $0<t\le1/7$, Lean proves

$$
\frac1t-\frac72t\le H(t)\le\frac1t-3t.
$$

For a fraction $t=a/b$, this gives integer witnesses $m,M$ with $m\log 2\le16H(t)\le M\log 2$. The verifier bounds $\log 2$ between $693147180/10^9$ and $693147181/10^9$. Let $l/2^d$ bound the largest preceding bracket endpoint from above, and $u/2^e$ bound the smallest following endpoint from below. The two integer inequalities

$$
l^{16}2^M < 2^{16d},\qquad 2^{16e}<u^{16}2^m
$$

then give $l/2^d<\exp(-H(t))<u/2^e$. The significands use at most eight bits. Every integer inequality for every one of the 12,795 fractions passes by reduction in Lean's kernel. [Universal cotangent estimate](AngularPlacementEnvelope.lean) · [Integer conditions](AngularFenceData.lean) · [Soundness proof](AngularPlacementCheck.lean) · [Theorem over the complete table](ArchivedAngularPlacement.lean) · [Original-phase comparison](AngularPlacementGeometry.lean)

## Verification

On 2 December 2026 the native Lean 4.33.1 build checked the generated table, its real-valued interpretation, and the translation to the original phase coordinates. The finite Boolean theorem uses only propositional extensionality. The real-valued theorems use propositional extensionality, classical choice, and quotient soundness. A fresh run of the reproduction driver passed all six bundled kernel replays and all five declared axiom audits. An independent agent-assisted reviewer authenticated the 22 source shards, reconstructed the exact extrema, and checked the cotangent, logarithm, and dyadic inequality directions. [Raw native report](angular-fences-verified.txt) · [Independent review](https://github.com/ProgramComputer/open-math-research/pull/400#pullrequestreview-6157574703) The generated Lean source has SHA-256 `2b0b8d0424a19058b7a6168812f1c5ad65c60441c69b373d35f2f8c530221d52`. The eight-integer table has SHA-256 `c6fed5d30256b1c00e0c9d9f43f4a9db11c9a3be8315bc962154f584ef3fc868`. The source ledger is pinned to commit `97b252e4e9a8c53cda29bff6c95fb0bcbd8d8c37`; its complete decompressed stream has SHA-256 `8f8115d4f203840560dd74f7cf12654d0bca00561c8ff473f27ed6af3f20a73e`. [Authenticated source ledger](../../intermediate/witness-ledger/README.md) · [Certificate generator](generate-angular-cert.py)

Use a full Git checkout containing the pinned ledger commit. Prepare the common-pin project by running the mixed-window build in the linked instructions. From the repository root, point the following command at that completed build directory. The script checks the exact Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. It regenerates the table, checks its digest, compiles the modules in a fresh directory, inspects the axiom output, and calls the bundled checker. [Mixed-window build](mixed-windows.md) · [Replay driver](check-archived-angles.py)

```sh
src="$PWD/topics/long-cycle-excedances/lean/angular-interlacing"
cd /tmp/long-cycle-mixed-windows
lake env python3 -Bu "$src/check-archived-angles.py" --mathlib .lake/packages/mathlib /tmp/long-cycle-archived-angles
```
