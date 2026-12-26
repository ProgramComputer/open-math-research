# Independent review of the vertical side estimate

26 December 2026. Agent-assisted mathematical, exposition and Lean source review for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726).

**Verdict.** The proposed vertical estimate passes. For every integer $n>0$ and $0<u<1$, let $q$ be the block optimizer with $q(1,1)=1$, parity $n$ in $x$ and even parity in $y$. For $|y|\le1$, the proof gives $q(1,y)>0$ and, for odd $n$, $q(1,y)>1/16$. At the left side the value is $(-1)^n q(1,y)$. In particular a zero in the closed square has $|x|<1$. I found no mathematical gap.

## Target and formal scope

I compared the local text of Cui, Ding and Wu, [arXiv:2212.05045v1, §3.7, Conjecture 3.2, printed p. 20](https://arxiv.org/pdf/2212.05045v1#page=20), with the paired edge means in (3.20), the quotient in Lemma 3.20 and criticality in (3.47). For total degree $k$, the original claim asks for equality of the infima over nonnegative polynomials and squares and attainment by a nonzero square, for every $-1\le\theta\le1$. The zero-denominator value is $+\infty$.

In the spatial reduction, $n=\lfloor k/2\rfloor\ge2$. The hypotheses in `VerticalTest` agree with those of `Exclusion` in `SpatialTest.lean`. The same `BlockRoot`, normalization and strict parameter interval occur in both. The last conclusion of `VerticalTest` gives exactly the first required strict coordinate inequality, even without assuming a zero of `second`. The existence assertion in `via_block_path` supplies the normalized optimizer. The sign estimate leaves the horizontal condition $|y|<1$ at common zeros and the nonvanishing of the integrated divided-difference determinant to separate arguments. It does not by itself give the original equality or attainment.

## Mathematical checks

1. Set $a=\mathrm{blockRate}(n,u)$, $c=(1+u)a$, $d=(1-u)a$ and $M=C_n$. The trial estimate $cM+d\le1$ gives $0<d<c<1/M$. Stationarity converts each moment of $q$ for the tilted product form into $cd$ times the matching corner moment. In the transposed kernel, the difference of even $y$ kernels at indices $2i,2i-2$ vanishes on tests of $y$ degree below $2i$. Otherwise the $x$ degree is at most $n-2i$, so reproduction in $x$ applies. This includes the last layer when $n$ is even. Telescoping and strict positivity of the product form give the full polynomial identity. Evaluation at the corner gives the scalar equation. Below the first pole its positive solution is unique by monotonicity of the kernel increments and strict increase of $cd$ along the rate parameter.
2. Summing by parts gives the claimed weights. With $A=C_{2j}$, $B=C_{n-2j}$ and $L=C_{n-2j-2}$, using zero for negative indices, their numerator is $cdA(B-L)$ and denominator is $(1-dA)(1-cB)(1-cL)$. Every factor has the required sign. The corner gives unit total mass. For $0<2j<n$, substituting $c=d=1/M$ gives $MA(B-L)/((M-A)(M-B)(M-L))$. I cross-multiplied this expression with both displayed majorants. The odd last index is included. The even last index must be treated separately, as done in the proof.
3. Differentiating the Legendre equation gives $(1-y^2)r_l''-4yr_l'+l(l+3)r_l=0$. The change of variables and the energy derivative have the stated factors. For $l\ge6$, $K/2\ge27$, so the splitting point $6$ lies inside the interval. For $0<v\le6$ the successive absolute ratios after index $i\ge2$ are at most $6/((i+1)(i+2))$ for values and $6/(i(i+2))$ for derivatives. At $v=0$, $s(0)=1$ and $s'(0)=-1/2$. The energy at $6$ is bounded above by $9/400+6/1600=21/800<1/36$. The small cases $l=2,4$ follow from the displayed identities.
4. Both corrected lines telescope from zero to one. The odd sum is empty when $n=1$. In the even case $m=1$, $w_1< w_0+1/4$ and $w_0+w_1=1$ give $w_0>3/8$. For $m\ge2$, the two correction costs sum to $11/(28m)$. Thus $1-2w_0+w_1/7<5/7$, equivalently $14w_0-2-w_1>0$. Dividing by 12 gives precisely the lower bound from the even kernel estimate.

## Independent arithmetic

I ran `python -B side_check.py` and `python -B wall_uniform.py` with Python 3.13.5 and SymPy 1.14.0. I also reconstructed the polynomials independently using sparse bivariate coefficient dictionaries and exact rational arithmetic. In place of an iterative Taylor update I used the closed form

$$
[v^i]s(v)=\frac{(-1)^i}{i!(i+1)!}\prod_{h=0}^{i-1}\left(1-\frac{h(h+3)}{K}\right).
$$

I checked the four Taylor expressions and their alternative nonnegative decompositions in `FixedSign.lean`. For the telescoping checks I formed the two rational values of $H$ separately and cleared the difference using $k_0(m-1)^3 Q C(i,j-1)C(i-1,j)$, where $C(x,y)=(x+1)(y+1)$ and $Q$ is the denominator of the scaled majorant. Here $k_0=4096$ for even degree and $32$ for odd degree. I retained the additional factor $(m-1)^2$ for the odd comparison. Every coefficient agreed with `VEvenCert.lean` and `VOddCert.lean`.

| Cleared expression | Nonzero coefficients | Minimum |
| --- | ---: | ---: |
| $-U'_6(v)$ | 36 | 17 |
| $U_5(6)+3/20$ | 5 | 1 |
| $-U_6(6)$ | 6 | 89 |
| $U'_5(6)+1/40$ | 4 | 14 |
| First correction | 5 | 8 |
| Pole correction | 6 | 18 |
| Even difference | 83 | 704 |
| Odd difference | 97 | 18 |

All constants are positive. The first four rows use primitive integer numerators. For the pole correction the cleared difference simplifies to $3m(6m+1)$, positive even at $m=1$. The six-term expansion uses $m=2+a+b$ and therefore covers $m\ge2$ directly.

## Lean coverage and exposition

I inspected the kernel, weight, telescoping and differential-equation modules, including `WaveResult.lean` and `VerticalResult.lean`. The source theorem `CellAverage.vertical : VerticalTest` applies `via_vertical` to `wave_bound`. This discharges the intermediate `WaveBound` premise. The weaker non-strict Taylor comparisons proved in Lean suffice because the final energy bound has strict slack. I checked the three supplied source manifests for the kernel, sides and telescoping modules. The recorded export for `vertical` lists only `propext`, `Classical.choice` and `Quot.sound`. I did not rebuild Lean or rerun the kernel replay.

The proof explains why the constant weight and the second-degree kernel control the sign. For assembly, keep the kernel formula accessible next to the estimate. Clarify that the reference titled “horizontal sides” supplies the same **scalar sum** after $2m-i+1=m+j+1$. Using that sum here requires no horizontal exclusion. Giving the positive clearing factor for the even difference and the short formula for the pole correction above would make the certificates easier to reproduce.
