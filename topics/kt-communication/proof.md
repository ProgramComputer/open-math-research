# One underfunded round is enough

We use the [KT potential, Theorem 4](https://arxiv.org/pdf/2510.15644v1#page=8) with unit endowment, the plane with its Euclidean norm, and the fixed matrix $W$ in the [statement](README.md). It preserves the mean and multiplies the difference by $1/2$. The two nodes are indexed by $\sigma=\pm1$. Each starts with state zero. At round $t$ the prediction is $F_{t-1}(\Vert G\Vert)G/t$ from the local state $G$. Subtract a subgradient of the local loss at this prediction, then multiply the stacked states by $W^{q(t)}$.

Network regret at zero adds the average over **all four** combinations of a node's loss and a node's prediction, less the average loss at zero. This is [equation (2)](https://arxiv.org/pdf/2510.15644v1#page=1). We write $c_t$ for this one-round difference.

## The potential

For integers $j\ge0$ and $|x|\lt j+1$ write

$$
F_j(x)=\frac{2^j\Gamma((j+1+x)/2)\Gamma((j+1-x)/2)}{\pi j!},
\qquad H_j=F_j(j).
$$

The Gamma recurrence gives $F_{j+1}(x\pm1)=(1\pm x/(j+1))F_j(x)$. In particular, $H_0=1$ and $H_{j+1}/H_j=(2j+1)/(j+1)$. Induction gives $H_j\ge 2^j/(2j+1)$. Two steps from $0$ through $1$ back to $0$ multiply $F_{2j}(0)$ by $(2j+1)/(2j+2)$, so $F_{2j}(0)\le1$.

Evenness and log-convexity give monotonicity on the nonnegative half of the domain. We will also use, for $m,k\ge0$ integers and $0\le e\le1/2$,

$$
F_{m+k}(m-k-e)\ge (1-me)F_{m+k}(m-k).
$$

At $m=0$ the shifted argument has greater absolute value. Increasing $m$ from $i$ to $i+1$ multiplies the ratio of shifted to unshifted values by $1-e/(2i+1)$, so the ratio is at least $(1-e)^m\ge1-me$.

## A fixed sequence

Take any $n,B\ge0$ integers. Set $M=n+2$, $r=2^{-B}$, $d=r/(32M^2)$, $e=d^2$ and $A=(M-1)H_{M-1}/M$. The following table gives the losses through round $2M$.

| Round | $\ell_{\sigma,t}(x,y)$ |
|---|---|
| $1\le t\le n$ | $-x$ |
| $t=M-1$ | $-(1-e)x-\sigma d y$ |
| $t=M$ | $\max\lbrace -x,-A-\sigma y\rbrace$ |
| $M\lt t\le 2M$ | $x$ |

They vanish at zero. The perturbed linear loss has squared slope norm $1-e+e^2\le1$. The maximum of two affine functions with unit slopes is convex and 1-Lipschitz. These losses use the cap $B$ and no realized count.

**Until the split.** The states before each of the first $M-1$ predictions are $(t-1,0)$. The first coordinate of the prediction is $H_t-H_{t-1}$. Since the horizontal coefficient is at least $-1$, the cumulative cost through $M-1$ is at least $1-H_{M-1}$.

**At the split.** Let $a=2^{-q(M-1)}$. After the perturbed update the two states are $(M-1-e,\sigma ad)$. Their common length $D$ lies in $[M-1-e,M-1]$ by squaring and using $a^2d^2\le e$. Predictions are $(X,\sigma Y)$, where

$$
X=\frac{M-1-e}{M}F_{M-1}(D)\lt A,\qquad
\frac{Y}{2}=\frac{ad}{2M}F_{M-1}(D)\ge\frac{ad}{8M}H_M.
$$

Indeed, the shift inequality and $(M-1)e\le1/2$ give $F_{M-1}(D)\ge H_{M-1}/2\ge H_M/4$. Locally $-X\gt -A-Y$, so the gradient is $(-1,0)$ at either node. Across nodes the loss is at least $-A+Y$. Averaging gives $c_M\ge-A+Y/2$. Because $A=H_M-H_{M-1}$, the cumulative cost is now at least $1-H_M+adH_M/(8M)$.

**Reverse the direction.** After round $M+k$ the states are $(M-k-e,\sigma y_k)$ with $|y_k|\le d$ for $0\le k\lt M$. The sign of the last common gradient explains the extra unit in the first coordinate at $k=0$. All following gradients are $(1,0)$.

Write $P_k=F_{M+k}(M-k)$. The recurrence gives $P_k-P_{k+1}=(M-k)P_k/(M+k+1)$. The state length is at least $M-k-e$ and at most $M-k$ by the same square comparison. Since $M-k\ge1$, monotonicity and the shift inequality imply

$$
c_{M+k+1}\ge (1-e)(1-Me)(P_k-P_{k+1})
\ge (1-(M+1)e)(P_k-P_{k+1}).
$$

Summing telescopes from $P_0=H_M$ to $P_M=F_{2M}(0)\le1$. Thus

$$
R_{2M}^{\mathrm{net}}(0)\ge
H_M\left(\frac{ad}{8M}-(M+1)d^2\right).
$$

If $q(n+1)\le B$ then $a\ge r$. Substituting $d$ gives a factor at least $r^2/(1024M^3)$, proving the [finite bound](README.md#result).

## Consequences

Take $B=q(n+1)$ for a prescribed schedule. From the sharper finite estimate, regret at most $2M$ for all large $M$ would require

$$
M-2q(n+1)\le \log_2\bigl(2048M^4(2M+1)\bigr).
$$

This yields $q(t)\ge t/2-(5/2)\log_2t-O(1)$ and hence at least $T^2/4-O(T\log T)$ mixing steps through horizon $T$. The formal proof uses $H_M\ge(3/2)^n$ and an elementary exponential comparison to obtain the weaker constants stated in the README. Either argument excludes every bounded prescribed schedule.

A uniform cap on an adaptive schedule also fails, since the same sequence applies to every realization respecting the cap. The cumulative argument uses the same prescribed schedule across inputs. It gives no quadratic lower bound along a single adaptive trajectory.

Zero is a legitimate fixed comparator. It need not minimize cumulative loss through $2M$. To make it a minimizer in hindsight append one common loss $-ex$ at $2M+1$. The horizontal state then equals $-e$, so the extra payment is nonnegative. The total mean loss now has gradient zero at zero and is convex. This last observation is a paper corollary.

[Formalization and scope](verification.md) · [Manuscript](paper.tex)
