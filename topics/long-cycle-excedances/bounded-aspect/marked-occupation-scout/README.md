# Exact determinant bounds for aspect six through sixteen

For $k\ge250$ and $6k\le n\le16k$, this calculation checks nine-place
rational margins for a proposed uniform bound on the middle determinant
of the original rows at sizes $n$ and $n+1$. The least margin exceeds
$235765732/10^9$. The calculation applies on $n\sin^2\theta\ge6/5$ and
$0\lt\theta\le\pi/2$. It reproduces the whole-bin calculation in a separate
implementation with integer convolution. The comparison from the
coefficients of the original rows to the five uniform cost bounds is
still being formalized.
[Marked-factor argument](https://github.com/ProgramComputer/open-math-research/pull/413) ·
[Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/4)

## Degree constraints in the marked term

On each slab $Lk\le n\le Uk$ with $U=L+1$, write $S=\sin\theta$ and
$A=kS$. The program rounds $\sqrt{(6/5)250/U}$ downward on the
$10^{-12}$ grid to obtain a lower bound $A_0$ for $A$. A selected companion
degree $s\ge k$ occupies bin $\lceil s/k\rceil$. For total degree $t$
and bin $b$, these choices give $t\le kb\le2t$. The primitive masses
after scaling by $k$ are bounded by $1$, $1/2+1/250$ and
$1/(2(b-1)!)$ for bins one, two and $b\ge3$, respectively.
[Probability differences](../../lean/paired-profile/CycleNumeratorVariation.lean) ·
[Original probability bounds](../../lean/probability-bands/RepositoryProbabilityBands.lean)

The cutoff jump uses the product coefficient of degree $n+1-k$.
For a term containing a regular companion, mark one such factor. If
the other selected factors occupy bin $b$, the marked degree $s$ is
fixed and exceeds $gk$, where $g=\max(1,L-1-b)$. The absolute regular
difference after scaling by $k^2$ is at most one for $g=1$ and
$1/(2g!)$ for $g\ge2$. The marked factor also has radial exponent
$s-1\ge(g-1/250)k$. These two bounds apply before summing over possible
marked poles. When all selected companions have degree $k$, their
number $h$ satisfies $hk=n+1-k$, hence $h\ge L$. Their mass is bounded
by the corresponding elementary symmetric estimate.

For signed odd pole $p$ and exponent $m\ge32$ with $m\ge gk$, the
radial majorant is

$$
W(p,g)=\left(1+\frac{(p^2-1)(6/5)g}{32U}\right)^{-16}.
$$

For the zero companion bin the distinguished exponent is at least
$n$, so use $W(p,U)$ directly. The finite calculation multiplies the
nonnegative bin factors separately at each retained distinguished
pole and keeps the actual distances $|p-a|$. The first omitted pole
has modulus $P=33$. The inequality
$(P^2+1)(6/5)(1-1/250)\ge32U$ gives
$W(p,1-1/250)\le(P/p)^{16}W(P,1-1/250)$ for $p\ge P$.
Thus $2P^3W(P,1-1/250)$ bounds the weighted signed tail.
The estimate also bounds tails at greater radial exponents.
The code uses the uniform primitive mass $11/4$ before the division by
$A_0$ and the pole gap, and the product bound
$e^y\le(1-y/16)^{-16}$ for $0\le y\lt16$.

## Exact results

The columns after the aspect slab are the lower margin and the upper
ceilings for the five costs, all in billionths. The margin uses
$547/500$ for the principal degree-zero pair.

| $[L,U]$ | Margin | Principal deficit | Far value | Regular jump | Marked cutoff | All-cutoff terms |
|---|---:|---:|---:|---:|---:|---:|
| $[6,7]$ | 607044677 | 320637835 | 157855846 | 5995638 | 2464488 | 1517 |
| $[7,8]$ | 588837945 | 363261986 | 137976766 | 2649478 | 1273749 | 78 |
| $[8,9]$ | 557258773 | 407977132 | 127016690 | 1127159 | 620244 | 4 |
| $[9,10]$ | 518554591 | 453645319 | 121047713 | 464567 | 287812 | 1 |
| $[10,11]$ | 475914720 | 499860127 | 117909425 | 187212 | 128518 | 1 |
| $[11,12]$ | 430931179 | 546484480 | 116449607 | 77980 | 56755 | 1 |
| $[12,13]$ | 384370292 | 593483013 | 116072412 | 45459 | 28825 | 1 |
| $[13,14]$ | 336501261 | 640866258 | 116542194 | 62664 | 27625 | 1 |
| $[14,15]$ | 287190111 | 688675763 | 117933865 | 144668 | 55594 | 1 |
| $[15,16]$ | 235765732 | 736993901 | 120747816 | 354736 | 137816 | 1 |

The range contains 2,856,955 pairs in the current finite Lean
remainder. A determinant proof throughout this band would cover the
whole middle interval for these pairs, since the integer seam has sine
load above $6/5$. The original exterior witnesses already apply at
$n\ge1500$ and $n\lt10000$ in this range.
[Original exterior theorem](../../lean/all-aspect-exterior/IntermediateOrderedExterior.lean) ·
[Determinant-to-root-list adapter](https://github.com/ProgramComputer/open-math-research/pull/415)

Run the [exact checker](check.py) from the repository root with Python
3.9 or later.

~~~sh
python3 -B topics/long-cycle-excedances/bounded-aspect/marked-occupation-scout/check.py
~~~

Lean 4 checks the signed principal coefficient comparison below twice
the cutoff. The signed wedge has partial formal verification.
[Signed first middle cells below cutoff 200](low-angle-wedge.md)
