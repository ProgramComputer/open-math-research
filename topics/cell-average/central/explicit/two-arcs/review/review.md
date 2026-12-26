# Review of the two short arcs

**Independent agent-assisted review, 26 December 2026.** The mathematical reduction and the implementation in [the sign test](../compact.md) pass my review under the arithmetic assumptions in Section 6. I checked selected orders independently. The result for the entire range also requires the successful stride-one run described in Section 7. That run was still in progress during this review. There is no Lean or Rocq verification.

## Scope and prior results

I compared Theorem 1 with [Cui, Ding and Wu, arXiv:2212.05045v1, Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20). They ask for equality of the two infima and a nonzero square root attaining the common value. Theorem 1 concerns total degree $k=4m$ or $4m+1$ for $128\le m\le4729$, at every $-1\le\theta\le1$. It leaves the other degrees and the tensor-product question outside its scope.

I used the earlier reviewed results as inputs. I checked the following points in passing from those results to this calculation.

* [Continuation](../../../path.md) applies with the [modified auxiliary polynomial](../../../bend/bend.md) by Lemma 2 there. The [effective choice](../../../effective-even/horizontal.md) is analytic, starts at zero and stays below one. Orthogonality and the signs on the four sides are preserved. The [horizontal](../../../effective-even/finite.md) and [vertical](../../../effective-even/vertical-finite.md) tests cover this entire range. Reflection suffices to consider the positive quadrant. The [scalings](../../../even-axis/matrix.md#1-notation) of the two node equations are nonzero for $t>0$.
* After the [horizontal exclusion](../../phase/horizontal.md) and [two-radius bound](../../outer/outer.md), the [projection](../../projection.md) has $r>1/2$ and both radii in $(1,220)$. Its algebraic identities only require $t>0$ in the interval under study. The older quantitative estimates that assumed $t\ge1/4$ or a large radius are unnecessary here.
* A positive residual rule through degree $2n$ proves the lower bound on all nonnegative polynomials. Reflection gives degree $2n+1$. The maximizing square in the definition of $z$ attains the reciprocal $1/((1+|\theta|)z)$. The starting and compact-limit rules cover $t=0$ and $t=1$, respectively. The sign test works for the entire intervening path.

## Sign and interpolation

The leading estimate uses $t(1+\rho)/\delta>(1-.6515t)/(1+2/N^2)$. The denominator costs less than $.0001$ at $N\ge257$. For the first order, the comparison of coefficients in [equation (6)](../../sharpen/README.md#2-leading-terms-above-the-horizontal-band) remains valid for the whole arc. With $\ell=(z-t)/(z-1)$ the constant contribution costs at most $b+2\ell v^2+v^2+ehv^2$. The remaining difference costs at most $1.501(b+(1+h/3)v^2)$, since the signed factor before multiplication is $-b+(1+h/3)v^2-hv^4$. Their sum is below $6v^2+6/N^2$. The real second solution estimate for $\gamma$ uses $1\le Nv\le N$. The earlier restriction to $Nv<16$ was needed for a numerical simplification that is avoided here. The second order uses $|E_1|\le1$, $1.501\cdot1.5<2.26$ and $N/(2N-1)<.51$. In the bound on $X-1$ one can group $1-ehv^2$ with the coefficient of $u^2\delta/N$. This leaves only $ehv^2$ outside that coefficient.

I derived both mixed formulas from the terminal states. The factor $N/w$ converts $w^2p_{2j}$ to $Nq_{2j}/(2j)$. In the first order $x\sigma\omega_j N/(wg_j)=c(1-\omega_j)$ gives exactly the subtraction in formula $K$. In the second order the coefficient of $\widetilde b_1$ in the first term has the minus sign and factor $xwM_f/N$ stated in Lemma 4. The term $T$ allows for this correction using $x\le1$. The two factors of $g_j$ in $Z$ account separately for $1-\omega_j$ and the difference $b_l-a_l$. [Exact substitutions](factors.py) checked these algebraic identities on 192 rational examples with independent row and column entries.

Both retained factors of the first sum increase with $i$. Thus a threshold pair retains a suffix that can change from $K$ to $L$ once. Its change point may coincide with its start or be beyond the last term. The second order gives prefixes. I checked that the lower bounds allow the empty choices. Separate minimizing directions for two suffixes give a lower bound for a shared direction. Affine interpolation in $t$ applies after fixing the direction and the cutoffs, so no smoothness of the actual minimizing choices is required.

The power series of the [sine interpolation identity](../../../odd-exchange/full-square/sign.md#31-a-one-dimensional-interpolation-lemma) truncated after index ten reproduces the expansion through degree 21. Both endpoints together use 22 nodes. The paired product bound and Bernstein inequality give the stated tail. In the column, the potentially singular second-state quotient extends because each term in $h_{2j+1,2}$ contains $w$. The other quotient occurs in a product with $V_x$. The frequency bounds follow even at the smallest $N$. I checked that the interpolation error uses one column formula per index, before the separate lower bounds on suffixes are taken.

## Implementation and arithmetic

I inspected [the two-lane code](../states.hpp), [the grid traversal](../compact.cpp) and [the constant checks](../constants.py). The backward step forms both first coordinates before changing the second ones. The row derivative is scaled by $N^2$. The quarter-circle minimum uses only the negative part of the cross coefficient. The column formula stored at index $i$ uses degree $2(m-i)+1$. The reverse scan for the first order simultaneously visits the second-order prefixes in increasing order.

The nine-slot buffer has all samples required by an evaluation centered three steps before the latest sample. The fourth difference uses weights $1,-4,6,-4,1$ divided by 16. Its centers cover the eight extra fine steps at either end. Unused vector lanes do not enter a minimum. I independently enumerated the four corners of every cell intersecting $B\le A$ in retained rectangles. The test includes all required corners, including diagonal contacts. The exact expected counts are

| $m$ | Rectangles per order | Coarse corners per order including lane padding |
|---|---:|---:|
| 128–255 | 72 | 60,608 |
| 256–4729 | 62 | 24,308 |

These give 286,604 rectangles and 272,554,948,356 inner terms under the program's counting convention. All integer array indices fit in 32 bits and the counters fit in signed 64 bits.

I checked the rotation errors, the two coefficient envelopes, the error in the products, the losses from restoring coefficients and the scalar bounds. For example, the unweighted cross coefficient of part 2 costs at most $273 A_j+T_j$ before multiplication by $K_i$. Thus its absolute sum after row multiplication is below $.51(273\cdot24+6000)$, even before the factor $1/2$ in the norm. The ordinary summation bound in Section 6.4 applies to that coefficient too. The error multipliers $5$ and $6$ for the interpolation and size bounds follow from the sample operator norms. In the interpolation product error their combination costs at most $5\cdot6+1\cdot5=35$. The factor 36 covers both calculations. The separate allowances sum to $.00091$, below the abort level $.002$.

I compiled on arm64 with Apple Clang 21.0.0. The optimized LLVM output used a two-lane square root and contained no fused multiply-add or reassociation flags. This inspection does not certify the platform's logarithm accuracy. The floating-point and library assumptions in Section 6 remain in force.

## Reproduction

Use Python 3.11 or newer with the standard library and Clang with the vector builtins required in Section 7. I used Python 3.13.5. Keep assertions enabled and run from this directory.

```sh
python3 -B ../constants.py
python3 -B ../../outer/review/constants.py
python3 -B factors.py
python3 -B audit.py
clang++ -std=c++20 -O3 -Wall -Wextra -ffp-contract=off -fsanitize=undefined -fno-sanitize-recover=all ../compact.cpp -o /tmp/even-arcs-sanitized
for m in 128 255 256 257 4729
do
    /tmp/even-arcs-sanitized "$m" "$m" 1
done
```

The scalar and algebraic checks passed. The five sanitizer runs gave respective minima $.0647749888$, $.0908886017$, $.0098048214$, $.0098769467$ and $.0246886765$ without diagnostics.

[The comparison script](audit.py) evaluates three rectangles independently at 35 decimal digits. It uses the ordinary scalar three-term recurrence for the Legendre polynomial and for two solutions $V_k=w p_k$ with fixed terminal conditions. It recovers backward derivatives by $h_k=k(V_{k-1}-xV_k)/w$ and forward derivatives by $P_{k+1}'-P_{k-1}'=(2k+1)P_k$. It stores the full fine grids, computes the differences directly and accumulates $L-K$ term by term. It then compares 18 quantities per rectangle against a temporary copy of the production program with diagnostic output added. These samples test agreement of separate implementations. The uniform error bound comes from the argument in Section 6.

| $m$ | $B_-$ | $A_-$ | First margin | Second margin | Largest absolute difference, rounded |
|---:|---:|---:|---:|---:|---:|
| 128 | 198 | 198 | .0647749888 | .0876732077 | $1.79\cdot10^{-15}$ |
| 256 | 16 | 16 | .0098048214 | .1635507087 | $1.70\cdot10^{-14}$ |
| 4729 | 1 | 1 | .1372656869 | .3320952854 | $1.57\cdot10^{-12}$ |

After the full production run, passing its log as the optional argument to `python3 -B audit.py ../full.log` also checks each progress count, the final bounds of the run, the minimum against the threshold and the total number of padded terms.

## Readability

The proof explains why the two directions differ and why only the angular factors require fine grids. The table of column formulas and the order of interpolation and minimization make the main cancellation checkable. I suggested linking the modified continuation explicitly, stating the reciprocal objective value and explaining why the projection identities hold below the earlier weight cutoff. I found no substantive objection to the proposed partial result.
