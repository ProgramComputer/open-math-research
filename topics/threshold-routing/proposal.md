# Threshold admission under forced priority routing

Consider Kenneth C. Chong, Shane G. Henderson and Mark E. Lewis, [Two-Class Routing with Admission Control and Strict Priorities](https://doi.org/10.1017/S0269964817000195), and the conjecture in [their author copy §5.2 p. 11](https://people.orie.cornell.edu/shane/pubs/chohenlew17.pdf#page=11) and §7. The target is the threshold-policy conjecture in prose. Equation (10) repeats the same inequality twice in this copy.

Let $i,j$ count busy servers in pools A and B of sizes $a,b$. High arrivals must use A if possible (reward $P$), otherwise B if possible (reward $q$). Low arrivals can be rejected or served on either free type for reward $r$. Lost arrivals earn zero. Assume $P\ge r>q\ge0$. Arrival streams have independent Poisson rates $h,l$ in units of the common exponential service rate. Write $\Lambda=h+l+a+b$. Each step samples arrivals and busy-server departures with probabilities $h,l,i,j$ divided by $\Lambda$, with the remaining probability a self-loop.

**Proposed theorem.** For every discounted criterion $0\le\alpha<1$ and also for average reward there exists an optimal stationary rule that always takes low arrivals on B when possible and otherwise takes them on A exactly if $i<t$, for some $0\le t\le a$. The cutoff can depend on the criterion. No finite-horizon claim is made.

Initially restrict low admissions to always accepting on B if $j<b$. Set $V=\alpha v_\alpha$ and $\delta=\Lambda(1-\alpha)/\alpha$, $c=0$ for positive discount. For average reward use bias $V$, $\delta=0$, $c$ the optimal per-step reward times $\Lambda$. At $\alpha=0$ myopic acceptance works. In the restricted model, write the Bellman equation as

$$
 c+(\delta+h+l+i+j)V_{ij}=h H_{ij}+l L_{ij}+i V_{i-1,j}+jV_{i,j-1}.
 \tag{1}
$$

Here $H$ equals $P+V_{i+1,j}$ for $i<a$, then $q+V_{a,j+1}$ if $j<b$, and $V_{ab}$ when full. Similarly $L$ equals $r+V_{i,j+1}$ if $j<b$, then $\max(V_{ib},r+V_{i+1,b})$ if $i<a$, and $V_{ab}$ when full. Omit zero-multiplier terms throughout.

Set $\rho=1+\delta$, $K=P-q$ and

$$
 A_{ij}=V_{ij}-V_{i+1,j},\qquad B_{ij}=V_{ij}-V_{i,j+1},\qquad G_{ij}=A_{ij}-B_{ij}=V_{i,j+1}-V_{i+1,j}.
$$

**Lemma 1.** We have $B\le r$ and $0\le G\le K$. In particular the restriction on low admissions is optimal also in the original problem.

Subtract (1) vertically. For $i\le a,j<b$ we have

$$
 (\rho+h+l+i+j)B_{ij}=h U_{ij}+l W_{ij}+i B_{i-1,j}+j B_{i,j-1},
$$

where $U$ is $B_{i+1,j}$ if $i<a$, then $B_{a,j+1}$ if $j+1<b$, otherwise $q$. Here $W$ is $B_{i,j+1}$ if $j+1<b$, then $\min(r,A_{ib})$ if $i<a$, otherwise $r$. A maximum above $r$ is impossible since the coefficient sum on the right is strictly smaller than the coefficient on the left.

Subtract (1) at $(i+1,j)$ from (1) at $(i,j+1)$ for $i<a,j<b$. The extra departures have identical successors. Thus

$$
 (\rho+h+l+i+j)G_{ij}=h G_{i+1,j}+lG_{i,j+1}+iG_{i-1,j}+jG_{i,j-1},
 \tag{2}
$$

where $G_{a,j}=K$ and $G_{i,b}=(A_{ib}-r)^+$ are boundary symbols. Indeed the former corresponds to high arrivals with identical successors, the latter to the low-arrival difference $\max(V_{ib},r+V_{i+1,b})-(r+V_{i+1,b})$. A negative minimum is impossible. Moreover $G_{i,b-1}=A_{ib}-B_{i+1,b-1}\ge A_{ib}-r$, so $G_{i,b-1}\ge G_{i,b}$. Thus (2) also precludes a maximum above $K$. The bounds on $B$ and $G$ justify the restriction even if low arrivals could choose either free type.

**Lemma 2.** $G_{ij}$ is nonincreasing in $j$ including the artificial boundary $j=b$. Indeed the last step was proved in Lemma 1. For $j\le b-2$ the difference $D_{ij}=G_{ij}-G_{i,j+1}$ satisfies

$$
 (\rho+1+h+l+i+j)D_{ij}=hD_{i+1,j}+lD_{i,j+1}+iD_{i-1,j}+jD_{i,j-1}
$$

by subtraction in (2), with $D_{a,j}=0$, $D_{i,b-1}\ge0$. A negative minimum is impossible.

If $a=0$ the B comparison finishes the proof. Assume $a\ge1$ henceforth.

## Reference profile

Set $T_b=r$, $d_b=0$ and for $j=b,\ldots,1$ define

$$
 d_{j-1}=\frac{\rho T_j+l d_j}{j},\qquad T_{j-1}=T_j+d_{j-1}.
 \tag{3}
$$

Thus $d_j=T_j-T_{j+1}$ for $j<b$. All $T_j$ are positive and $d_0\ge d_1\ge\cdots\ge d_b=0$. Indeed each backward step after the first increases the numerator and reduces the denominator. The residual

$$
 R_j=\rho T_j+l d_j-jd_{j-1}
$$

vanishes for $j>0$ and $R_0>0$. The profile compensates for low arrivals, B departures, and the extra marginal coefficient $\rho$.

Define an array by

$$
 X_{ij}=\begin{cases}
 A_{ij}-T_j&i<a,\\
 K+B_{aj}-T_j&i=a,\ j<b,\\
 P-r&i=a,\ j=b.
 \end{cases}
$$

The right column records the high-arrival differences at the A boundary. Along the top $j=b$ negative $X_{ib}$ strictly favors admission and positive $X_{ib}$ strictly favors rejection.

**Lemma 3.** For $i<a,j<b$,

$$
 (\rho+h+l+i+j)X_{ij}
 =hX_{i+1,j}+lX_{i,j+1}+iX_{i-1,j}+jX_{i,j-1}-R_j.
 \tag{4}
$$

At $j=b$ there is some $0\le\theta_i\le1$ such that

$$
 (\rho+h+l\theta_i+i+b)X_{ib}
 =(h+l\theta_i)X_{i+1,b}+iX_{i-1,b}+bX_{i,b-1}-R_b.
 \tag{5}
$$

**Proof.** Subtract (1) at $(i+1,j)$ from (1) at $(i,j)$. For $j<b$ the arrival differences are $X_{i+1,j}+T_j$ and $X_{i,j+1}+T_{j+1}$. At $i=a-1$ the high-arrival difference is $P-q+B_{aj}$. Substitution gives (4). At $j=b$ the high-arrival difference is $X_{i+1,b}+r$ even for $i=a-1$. Write $m(x)=(-x)^+$. The low-arrival difference is

$$
 A_{ib}+m(X_{ib})-m(X_{i+1,b}).
$$

This includes $i=a-1$ since $m(P-r)=0$. As $m$ is nonincreasing and 1-Lipschitz, the last two terms equal $\theta_i(X_{i+1,b}-X_{ib})$ for a suitable $\theta_i\in[0,1]$. Canceling the common low-arrival term and using (3) yields (5).

**Lemma 4.** The right-column sources below the corner are nondecreasing upwards. For $j<b$,

$$
 (\rho+h+l+a+j)X_{aj}
 =(h+l)X_{a,j+1}+aX_{a-1,j}+jX_{a,j-1}+S_j,
 \tag{6}
$$

where

$$
 S_j=\rho K+a(K-G_{a-1,j})-h d_j-R_j
      +\mathbf{1}_{j=b-1}l(r-q).
 \tag{7}
$$

**Proof.** Use the $B$ equation of Lemma 1 at $i=a$. Its terms involve $B_{aj}=X_{aj}+T_j-K$ and $B_{a-1,j}=X_{a-1,j}+T_j-G_{a-1,j}$. In the upward term at $j=b-1$, high and low arrivals yield $hq+lr$. The substitution $X_{ab}+T_b-K=q$ accounts for $(h+l)q$, leaving the correction $l(r-q)$. Collecting the terms in $T$ produces $-R_j-hd_j$. Lemma 2, decreasing $d_j$, $R_j=0$ for $j>0$, and $r>q$ give the stated order.

## Ordered sources force a cutoff

**Lemma 5.** No top vertex $(u,b)$ with $X_{ub}>0$ lies strictly to the left of a top vertex $(v,b)$ with $X_{vb}<0$.

**Proof.** Each noncorner equation (4)–(6) is a nonnegative weighted sum of horizontal and vertical neighbors plus a source, with coefficient sum smaller than the left-hand coefficient by $\rho>0$. At a positive vertex with nonpositive source some neighbor is strictly larger. Following such neighbors must terminate in this finite grid. Hence any positive vertex has an all-positive path to the corner $(a,b)$ or to a positive source on the right. The analogous descent from a negative vertex ends at a negative source, since $X_{ab}=P-r\ge0$. These sources lie on the bottom or on the right. By Lemma 4 any negative source on the right is below every positive endpoint there, counting a positive corner as an endpoint.

If $u<v$ as in the claim, the two paths are vertex-disjoint. Let the positive path end at $(a,k)$. The negative path starts to the right of the positive start and ends on the bottom or on the right below height $k$. This is impossible on a rectangular grid. Here is an elementary verification that also handles paths touching the boundary repeatedly.

Prepend the downward step from $(u,b+1)$ to $(u,b)$ to the positive path. At a grid vertex $(x,y)$ off this path, count the downward crossings of the level $y+1/2$ in columns strictly less than $x$, minus the upward crossings. This integer is constant on adjacent off-path vertices. For horizontal neighbors, a change would require a crossing in the left neighbor's column through that vertex. For vertical neighbors, sum the net flow along the intervening row in columns strictly less than $x$. This row segment has no path endpoint because the first is above the grid and the last is in column $a$. No step can leave that segment horizontally without passing through the upper neighbor. Thus the counts agree.

The count at $(v,b)$ is one. At any off-path bottom vertex it is zero by the same flow balance on row zero, since there are no edges below the bottom. At any off-path vertex $(a,y)$ with $y<k$ it is also zero. Both endpoints are above this level and a crossing in column $a$ would visit the vertex. This contradicts constancy along the negative path.

If there is a strictly positive top comparison among $i<a$, take $t$ to be its first index. Otherwise take $t=a$. All comparisons before $t$ are nonpositive, and Lemma 5 ensures that all from $t$ onwards are nonnegative. Thus the stated cutoff attains every Bellman maximum. This includes $b=0$, when (5) is the only equation outside the corner.

## Bellman existence and comparison with all policies

For completeness, assume $a+b>0$, the empty-capacity case being immediate. In the restricted discounted problem the one-step maximization operator on unscaled values is an $\alpha$-contraction on a finite-dimensional complete space. Its fixed point gives (1) after multiplying by $\Lambda$ and canceling dummy transitions. Iterating the one-step inequality, then using boundedness to drop the discounted terminal term, shows that any maximizing stationary rule is optimal against all admissible policies. After Lemma 1 this comparison also allows either free type for a low arrival.

Here is a direct justification of the average equation. Every block of $a+b$ steps has conditional probability at least $\Lambda^{-(a+b)}$ of hitting the empty state, under every policy. Indeed one can require departures until empty, each of probability at least $1/\Lambda$. Thus the expected hitting time is bounded by a common constant $M$. Splitting at this hitting time gives $v_\alpha(i,j)\le PM+v_\alpha(0,0)$. Following any admissible rule until empty and then optimizing gives the reverse inequality with the same error since $1-\alpha^n\le n(1-\alpha)$ and $v_\alpha(0,0)\le P/(1-\alpha)$. Along some sequence $\alpha\uparrow1$ the centered vectors $\alpha(v_\alpha-v_\alpha(0,0))$ and the numbers $\Lambda(1-\alpha)v_\alpha(0,0)$ therefore converge. Subtract the constant from (1) and pass to this limit to get (1) with $\delta=0$ and $c$ the scalar limit. In that equation the expected reward plus the expected change of $V$ in one step is bounded by $c/\Lambda$, with equality under maximizing decisions. Summing over $n$ steps, dividing by $n$, and using boundedness of $V$ proves the upper average bound for every policy and attainment with a limit for the maximizing rule.
