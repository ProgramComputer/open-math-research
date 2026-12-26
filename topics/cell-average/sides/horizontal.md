# The horizontal sides and the interior test

ProgramComputer with OpenAI Codex, 26 December 2026. Supporting result for [Cui, Ding and Wu, Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20). Use $n=\lfloor k/2\rfloor\ge2$ and the notation of the [spatial theorem](../lean/spatial.md). Write $H$ for its second polynomial. Unlike the first polynomial, this one changes form with the parity of $n$.

**Theorem 1.** At $0<u<1$ there is no common zero on the square boundary. Consequently, in [the Lean reduction](../lean/Interior.lean) it suffices to prove $L(\Delta_{s,r})\ne0$ at all common zeros in the **open** square. This last assertion remains a hypothesis.

The [vertical theorem](vertical.md) already gives $|x|<1$ at a common zero. We prove $H(x,\pm1)\ne0$ there. Use $0<d<c$ and $cC_n<1$, where $C_j=(j+1)(j+2)/2$. These follow from $cC_n+d\le1$ and the positivity of the block rate.

## 1. Odd half degree

The estimate in [the earlier path argument](../central/path.md#3-the-two-remaining-sides) has a useful feature. It uses exactly the same scalar comparison as the vertical estimate with the two arguments exchanged.

**Lemma 2.** For odd $n=2m-1$, $H(x,\pm1)>1/16$ when $|x|\le1$.

**Proof.** Use $w_j(d,c)$ for the side weights in [Section 3](vertical.md#3-transfer-from-the-rate-equation) with $c,d$ exchanged. Evaluating the formula for $H$ at $1$ gives

$$
H(x,1)=1-cd(R(1,1)-R(x,1))=
1-\sum_{j=1}^{m-1} w_j(d,c)(1-r_{2j}(x)).
$$

The second equality is summation by parts on the differences of the even endpoint kernels in $R$. The constant cancels. The value at $-1$ is the same by parity. The weights need not sum to one after the exchange. Each displayed weight is bounded above by their values at $c=d=1/C_n$. The [odd telescoping estimate](wall_uniform.md) bounds the sum of those weights strictly below $3/4$. Apply $r_{2j}(x)\ge-1/4$ to obtain the lower bound $1-(3/4)(5/4)=1/16$ with strict inequality.

## 2. Even half degree

At $y=\pm1$ we have

$$
H(x,y)=y\big(1-(1-e)F_n(c)(x)-eF_{n-2}(c)(x)\big).
$$

We need a genuine convex combination and one strict inequality. The degree zero polynomial that occurs at $n=2$ can equal one.

**Lemma 3.** The correction in [Proposition 4](../lean/spatial.md#4-the-second-equation) satisfies $0\le e<1$.

**Proof.** All denominator factors are positive and the numerator is nonnegative. To control the small denominator $1-6d$, expand

$$
\begin{aligned}
&(1-6d)(1-c C_{n-2})-(1-c)(1-c C_n)\\
&\quad=6(c-d)(1-c C_{n-2})+2c(n-2)+c^2(n-2)(5n+1)/2\ge0.
\end{aligned}
$$

Thus the formula for $e$ gives

$$
e\le\frac{3(1+c)n(n-1)}{2(1-c)^2(2n+1)(2n-1)}<1,
$$

using $6c<1$, $3(1+c)<8(1-c)^2$ and $4n(n-1)<(2n+1)(2n-1)$.

**Lemma 4.** For even $l>0$, $c\ge0$, $cC_l<1$ and $|x|<1$, we have $F_l(c)(x)<1$.

**Proof.** By evenness take $0\le x<1$. The energy argument of [Lemma 2 of the vertical estimate](vertical.md) applies starting at $v=0$ for every $l>0$. Its initial value is one, so $D_l(x)\le C_l$.

We show $P_l(x)<1$. Put $j=l-1\ge1$, $h=1-x^2$, $f=P_j(x)$ and $g=P_j'(x)$. The Legendre equation implies that $j(j+1)f^2+hg^2$ has derivative $2xg^2$. Its value is therefore at most its value $j(j+1)$ at one. To get a strict inequality even at a zero of $g$, use the raising recurrence for $P_{j+1}$ and complete the square,

$$
(j+x^2)(j(j+1)f^2+hg^2)-j((j+1)xf-hg)^2
=h(j+1)(jf+xg)^2.
$$

Hence $j(j+1)^2 P_{j+1}(x)^2\le(j+x^2)j(j+1)<j(j+1)^2$. Finally, $F_l(c)=(1-cC_l)P_l+cD_l$ and $1-cC_l>0$, proving the strict bound.

**Proof of Theorem 1.** Lemmas 3 and 4 make the bracket in the even formula positive. Here $F_0(c)=1$, and the coefficient $1-e$ of $F_n(c)$ is strictly positive. Lemma 2 treats odd half degrees. Together with the vertical theorem this proves the boundary assertion. Apply the [spatial theorem](../lean/spatial.md) to get the [conditional statement](../lean/InteriorTest.lean). Its only geometric input is nonvanishing of the divided-difference residual at interior common zeros.
