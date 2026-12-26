# An effective cutoff in odd half degree

Partial theorem for [Cui, Ding and Wu, arXiv:2212.05045v1, Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20) and [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). Agent-assisted research. [Independent agent-assisted review](review/review.md) passed after correction of an endpoint estimate. No Lean or Rocq verification.

**Theorem 1.** Use the arithmetic assumptions of the [real radial certificate](../../explicit/integral/radial.md). For every even $N\ge2^{28}$, put $n=N-1$. On both ordinary total-degree spaces $k=2n,2n+1$, a square attains the optimum for every directional weight $-1\le\theta\le1$.

The [prior odd asymptotic result](../../odd-close/near.md) has no explicit first order. This comparison gives one. It leaves the intervening finite orders to address. The [earlier finite extension](../exchange.md#5-a-polynomial-test-on-the-whole-triangle) can be negative [away from a common node](../angular/obstruction.md). This argument uses the two node equations before taking estimates.

## 1. Why the real radial integral reappears

The collapse in the [finite exchange proof](../exchange.md) reduces the determinant to interactions with the highest degree layer. In a bounded angular region, the remaining double sum is small, but the projection of the modified terminal derivative can be arbitrarily small too. We tilt the projection on **both** axes by the corresponding terminal gap. This normalizes the terminal direction and gives exactly the two limiting transfer vectors of the [even comparison](../../explicit/limitgap/README.md#1-the-radial-integral). The corrected column cancels its leading value without dividing by a Legendre polynomial. A neighboring-degree recurrence controls the cancellation up to equal weights.

Throughout use the definitions and rows (1)–(8) of the exchange proof with the following notation.

* $N=2m$ is the top Legendre index. The symbol $N$ in the exchange proof stood for $B_{m-1}=M-N$ in our notation. Here $M=N(N+1)/2$, $\epsilon=1/N$, $L=\log N$.
* $0<t<1$ is the weight ratio. Write $\delta=z-M=t\sigma$, so $\sigma$ denotes the spectral slope called $h$ in the exchange proof.
* After reflection, the two coordinates are positive by [angular localization](../angular/uniform.md) in our degree range. The original coordinates have scaled angles $A,B$, meaning they are $\cos(A/N),\cos(B/N)$ respectively. After the optional exchange write $x=\cos(b/N)$ for the column, $y=\cos(a/N)$ for the row, where $a=\max(A,B)$ and $b=\min(A,B)$. Write $u=\sin(b/N),v=\sin(a/N)$.
* The weights on $x,y$ are $w_X,w_Y$ respectively. They are $t,1$ for $A\ge B$ in the first order of the even comparison, which uses **reversed** odd exchange. They are $1,t$ for $B\ge A$ in the second order, which uses **original** odd exchange. On the diagonal use either. The symbols $a,b$ in the exchange proof denoted $w_X/z,w_Y/z$.
* $h=2j/N$ is the row fraction and $l=2i/N$ the column fraction for $i+j=m$. Write $J=(1-w_Y h^2)/2$, $K=(1-w_X l^2)/2$.

## 2. Proof of Theorem 1

Suppose a triple exists. [Localization and the two coefficients](coordinates.md) give

$$
1\le b\le1025,\qquad b\le a\le8193,\qquad
\left|\delta-\frac{t}{\Lambda(t)}\right|\le(150+60L)\epsilon ,
$$

where $\Lambda(t)\ge\Lambda(1)=2/3-(4/9)\log 2>.358$ is the function in the even comparison. The [two tilted projections](projection.md) give the necessary equation

$$
0=1+M_1+M_2+\mathcal R .
$$

Here $M_1,M_2$ are single sums. [The error estimate](remainder.md) gives $|\mathcal R|<.021$. The [comparison of the single sums](mixed.md) gives

$$
\left|M_1+M_2-\frac{tI}{\Lambda(t)}\right|<.02
$$

for the real radial integral $I$ of the even comparison in the indicated order. If $a\le513$, the [radial certificate](../../explicit/integral/radial.md) gives $tI>-.20$. For $a\ge513$ the [large-angle argument](exterior.md) gives $|I|<.32$. Thus in either case

$$
1+M_1+M_2+\mathcal R>1-.32/.358-.041>0,
$$

a contradiction. The [continuation and square reduction](../exchange.md#1-from-the-original-question-to-two-even-rows), using the limiting rules at $t=0,1$, prove the theorem.

## 3. Checks

Use Python 3 with assertions enabled. From this directory run

~~~sh
python3 -B check.py
python3 -B exact.py
~~~

The first script checks numerical majorants in the proof, including the exterior angular ranges. The second uses exact rational arithmetic to compare the shifted states, corrected column and determinant grouping at small orders. It retains the residuals of the two rows away from a joint node. Neither script is a proof-assistant check. The bounded-angle sign test is the separate linked radial certificate.

The review found that the last denominator of the [remainder](remainder.md) can be small in reversed order. We now cancel it against the terminal factor and use $17000\epsilon$ in the endpoint estimate. The corrected remainder bound is below $.01655$ against a limit of $.021$. The [separate direct check](review/moments.py) uses the original moments. Run `python3 -B review/moments.py` from this folder and expect 96 passes in total across both orders.
