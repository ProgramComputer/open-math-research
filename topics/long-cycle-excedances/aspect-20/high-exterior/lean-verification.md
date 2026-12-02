# Formal exterior witnesses before the fractional sample

Let $E_{n,k}(t)$ enumerate permutations on $n$ labels with minimum cycle length $k$, weighted by their number of strict excedances. For $1000\le n<10000$, $k\ge2$ and $20k\le n$, write $H=\lfloor7\sqrt n/20\rfloor$ and $\theta_*=(H+5/6)\pi/n$. The proposed Lean theorem chooses increasing positive numbers $w_1,\ldots,w_H$ satisfying

$$
w_h<\exp(-\pi\cot\theta_*),\qquad E_{n,k}(-w_h)=0,\qquad
(-1)^{h+1}E_{n+1,k}(-w_h)>0.
$$

The range contains 2,461,500 size–cutoff pairs and 68,183,190 rank witnesses. Restriction to $k\ge8$ gives 2,407,500 pairs and 66,854,754 witnesses. These counts follow by summing $\lfloor n/20\rfloor-k_{\min}+1$ over the old sizes, with weight $H$ for the witness counts. The formal statement supplies distinct ordered witnesses. The middle-root and degree arguments are separate parts of the written interlacing proof. [Original-row theorem](OriginalHighExterior.lean)

For ranks $p\le\sqrt n/2$ the change in normalized coefficients is controlled by a sum of binomial masses on the mesh $j/p$. At $k\le25$ a generating-function tilt bounds the whole mesh. At $k\ge26$ the integral plus one maximum gives $p/(n+1)+43/(100\sqrt{k})$. The central denominator coefficient is at least $1/5$ when $k\le80$ and at least $4/35$ throughout the range. These bounds give the strict upper increment $57/100$ and lower increment $-1/1000$. [Small cutoffs](HighAspectSmallLoad.lean) · [Moderate cutoffs](HighAspectMode.lean) · [Relative increment](HighAspectIncrements.lean)

The far-rank and adjacent-ratio bounds supply the other hypotheses of the signed-window theorem. The midpoint lower bound for $\log(1+1/H)$ places the largest window before the fractional angular sample. [Far ranks and suppression](../../color-load-bounds/HighAspectFarColor.lean) · [Fractional angle bound](HighAspectPhaseCap.lean) · [Ordered selection](../../small-row-windows/OrderedWindowSample.lean)

## Reproduction

The research pin is Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The combined hosted audit is pending. The driver also rechecks the finite integer-sample theorem after factoring out the ordered selection lemma.

```sh
python3 -B topics/long-cycle-excedances/aspect-20/high-exterior/check-lean.py --plan
python3 -Bu topics/long-cycle-excedances/aspect-20/high-exterior/check-lean.py /tmp/long-cycle-fractional-exterior
```
