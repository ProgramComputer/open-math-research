# Independent review of the continuation argument

Open agent-assisted review, 26 December 2026. **Pass for [Theorem 1](path.md) as a partial reduction.** I found no mathematical gap. Failure of the square conjecture at a target parameter forces an earlier interior common zero of $q,B,W$. The argument leaves open whether such zeros occur. Finding one would require further analysis to decide the conjecture. No Lean or Rocq verification.

## Original claim

I checked the total-degree case of [Cui, Ding and Wu, arXiv:2212.05045v1, Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20) against [Lemma 3.20 and (3.47), pp. 16–17](https://arxiv.org/pdf/2212.05045v1#page=16). After exchanging axes, the denominator of the authors' ratio is $(1+|\theta|)(X+tY)(p)$. Positivity of $L$ on all nonnegative tests gives the lower bound $1/[(1+|\theta|)z]$. A zero denominator gives infinite ratio. The nonzero square $q^2$ attains the bound, as required for a critical polynomial.

## Orthogonality and the four sides

I checked the [angular argument](angular.md) for the simplicity and sign used here. For $t<1$ the strict sign in the boundary form forces definiteness of the maximizing angular matrix. In particular $q$ excludes both vertical sides, including the corners.

- For even $n$, the two terms of $B$ vanish separately under product integration against every multiplier of degree at most $n-1$. Their corner values cancel. Even at $t=0$ the coefficient of $P_n$ in $F_n(a,x)$ is positive because it equals $1-ac_{n-2}$. Thus $|F_n(a,x)|<1$ for $|x|<1$, excluding the remaining sides.
- For odd $n$, at $t=0$ the first factor of the product form is positive definite through the required degree $n-1$. For $0<t<1$ both factors are positive definite through degree $n$. Reproduction on $yh$ cancels the corner term for each even-even multiplier $h$. The other parities integrate to zero. Strict positivity of $L$ on the even-odd block is used only before $t=1$.

For the odd side bound, the last increment in $abR(x,1)$ cancels from the difference of endpoint kernels. For each earlier increment all denominators stay positive when bounding its coefficient by the value at $t=1,z=C_m$. I checked the [large-degree sum and five-vector bound](criterion.md). The latter gives $1-D_{2j}(x)/B_j\le5/4$, yielding the claimed lower bound $1/16$.

With Python 3.13.5 I ran `python3 -B wall.py`. I also recomputed all 99 sums by exact fractions using the canceled summand below with $j=m-i$ and $1\le i<m$.

$$
\frac{(4i-1)(2j+1)m(2m+1)}
{(2i-1)j[4(m+i)^2-1] (2m-i+1)}.
$$

Every sum agreed with [the script](wall.py), including the empty sum at $m=1$. The maximum was $587891845/799959888<3/4$ at $m=5$.

## Exactness and continuation

At $t=0$ the [Lobatto endpoint weights](../strip.md) sum to $1/c_n$. Removing them gives the required first factor. The grid is simple and the two polynomials are coprime. The annihilated multiples therefore have combined codimension $n(n+1)$ near zero. The divided-difference determinants have degree at most $2n-1$ and separate all grid branches, even for pairs sharing a coordinate. This proves local exactness. The moment identities then persist by analyticity without any global hypothesis on the quotient dimension.

At an earlier stopping parameter, bounded positive weights permit a simultaneous subsequential limit. For each label $W=w_PJ$ passes to the limit before combining coincident labels. Nonvanishing of $W$ forces positive weight and a simple zero. Local uniqueness then excludes coincident labels and extends all branches. At the target, compactness and continuity of the moments give a nonnegative rule. Reflection averaging covers total degree $2n+1$.

For example, when $n=1$, $q=x$ and $z=3+t$. The auxiliary polynomial is an even quadratic in $y$ alone. Since $L(B)=0$, its roots satisfy $y^2=L(y^2)/L(1)=(1-t)/3$. The two nodes have equal weights $1/(3+t)$ and merge at the origin at $t=1$. This illustrates why simplicity is needed only strictly before the target.
