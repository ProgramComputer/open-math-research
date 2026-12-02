# Intermediate aspect-eighteen original interlacing

The proposed endpoint covers the original old row of size $1000\le n<10000$ and its successor of size $n+1$ at the same cutoff $50\le k\le454$, with $18k\le n\le20k$. After division by the common zero, the rows have strictly alternating negative roots, with the old quotient of degree $n-2$. The original rows weakly interlace. The half-open slab $18k\le n<20k$ contains 203,790 pairs beyond the existing aspect-twenty theorem.

**Formal verification status:** Lean sources and exact rational ledgers are available. The full endpoint replay is pending.

The proof uses the same wider radius and positive pole-gap construction as the [aspect-twenty contour](../aspect-20/middle/two-circles/README.md). Its radial budget uses $r/(S\delta)$, where $r$ is the principal pole radius, $S=\pi/r$ and $\delta$ is the verified distance floor. The logarithmic cost is strictly less than $-17/8$. The old boundary error is below $1/8$ and the centered successor boundary error is below $S/4$.

The [minor-pole certificate](Aspect18MinorArithmetic.lean) checks the pointwise normalized residue ratio against $\exp(-2(i+1))$ at each enclosed odd pole with label $3+2i$. The resulting two minor sums are bounded by $1/6$ and $5S/9$. The old cosine error is therefore smaller than $7/24$, and the centered successor error is smaller than $29S/36$. The unit principal pair and the inequality below give the strict successor sign at each old zero in the contour region.

$$
(7/24)^2+(29/36)^2<1.
$$

The early signed root windows precede the fractional starting sample. Together with the centered signs they give the old and successor alternation for the original permutation enumerators. The final declaration is [`original_intermediate_aspect18_interlacing`](OriginalIntermediateAspect18Interlacing.lean).

From the repository root, reproduce the rational checks and rebuild with the pinned Lean 4.33.1 toolchain and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
python3 -B topics/long-cycle-excedances/aspect-18/generate_amplitude.py
python3 -B topics/long-cycle-excedances/aspect-20/middle/minor-residues/check_boxes.py --aspect18
python3 -Bu topics/long-cycle-excedances/aspect-18/check.py /tmp/omr-aspect18-proof
```

The rational checks cover 60 cutoff groups and 104 continuous height intervals, for 6,240 amplitude boxes. The minor ledger has 181 nonempty boxes, eight empty boxes and 723 inequalities. The reported ceilings for the worst log ratios are $-2.241734$ and $-2.067583$ per minor pole index, respectively.
