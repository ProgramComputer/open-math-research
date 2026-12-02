# Ordered exterior roots at sizes 251 through 999

Let $E_{n,k}(t)$ count permutations on $n$ labels by strict excedances, with every cycle of length at least $k$. Consider $251\le n<1000$, $k\ge8$ and $2k\le n$. Put $H=\lfloor7\sqrt n/20\rfloor$. The proposed theorem selects $H$ distinct negative roots $-w_h$ of $E_{n,k}$, ordered by increasing modulus. Each satisfies

$$
0<w_h<\exp\!\left[-\pi\cot\!\left(\frac{(H+1)\pi}{n}\right)\right],\qquad
(-1)^{h+1}E_{n+1,k}(-w_h)>0,\qquad 1\le h\le H.
$$

There are 228,632 admissible size–cutoff pairs and 1,975,329 corresponding rank witnesses. The increasing list supplies the exterior portion of the consecutive-interlacing argument. The statement gives no multiplicity assertion or count of additional roots in these intervals. [Original-row theorem](OriginalFiniteExterior.lean)

## Proof

At rank $h$, adjacent original coefficients determine the balance scale $u_h$. Control of near successor-coefficient increments and of the far tail gives a root in $(17u_h/20,23u_h/20)$ with the required successor sign. The windows are pairwise separated and the last one precedes the displayed angular sample. The rational suppression certificate supplies the last coefficient hypothesis for every rank in this range. [Signed-window argument](OriginalSignedWindow.lean) · [Near increments](../finite-increment-grid/OriginalFiniteIncrements.lean) · [Far tail](../color-load-bounds/SmallRowFarColor.lean) · [Scale separation](../lean/all-aspect-exterior/SmallRowScaleOrder.lean) · [Finite suppression](../finite-suppression/SuppressionComplete.lean) · [Ordered selection](OriginalOrderedWindows.lean)

## Verification

The combined research build uses Lean 4.33.1 at Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The end-to-end check of the combined source is pending.

```sh
python3 -B topics/long-cycle-excedances/small-row-windows/check.py --plan
python3 -Bu topics/long-cycle-excedances/small-row-windows/check.py /tmp/long-cycle-finite-exterior
```
