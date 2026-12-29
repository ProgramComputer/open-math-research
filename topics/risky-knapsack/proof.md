# The sharp linear programming bound for risky stochastic knapsack

For the question see [Barak and Talgam-Cohen, arXiv:2602.24042v2](https://arxiv.org/pdf/2602.24042v2#page=14), §4, Remark 2, printed p. 11. In a unit knapsack, each item has a known nonnegative value $v_i$ and an independent nonnegative random size $S_i$. An adaptive policy can inspect each size only after committing to inserting its item. It uses each item at most once and can stop at any time. The first overflow terminates play and destroys all value. There are finitely many items. Write $p_i=\Pr(S_i\le1)$, $w_i=p_iv_i$, $\mu_i=\mathbb E\min(S_i,1)$. Let $\Phi(t)$ maximize $\sum_i w_ix_i$ under $0\le x_i\le1$ and $\sum_i\mu_ix_i\le t$.

**Theorem.** Every adaptive policy has expected reward at most $\Phi(C)\le C\Phi(1)$, where $C=1+1/e<3/2$. The constant multiplying $\Phi(1)$ is sharp.

Give item $i$ synthetic value $a_i=\mu_i/p_i$ when $p_i>0$ and zero otherwise. At a live history, let $z$ be the sum of the synthetic values inserted and $r$ the capacity left. For positive remaining capacity define $c(w,r)=\exp(\min(0,(w-1)/r))$. Put $c(w,0)=1$. Our potential is

$$
F(z,r)=\max(1,z)+r c(z,r).
$$

For $a,s\ge0$, $0\le r\le1$, the following bound holds pointwise.

$$
\mathbf1_{s\le r} F(z+a,r-s)
\le F(z,r)+c(z+a,r)(a\mathbf1_{s\le1}-\min(s,1)).
$$

Here the left side is zero on overflow. In that case the right side is nonnegative since $F\ge1$, $0\le c\le1$. On success, $(r-s)c(z+a,r-s)\le(r-s)c(z+a,r)$ by monotonicity for positive capacities and direct evaluation when $r=s$. It suffices to check

$$
\max(1,z+a)+(r-a)c(z+a,r)\le F(z,r).
$$

This holds at $r=0$ since $\max(1,z+a)\le\max(1,z)+a$. For $r>0$, $z+a\ge1$, the left side is $z+r$, bounded by $F(z,r)$ since $e^u\ge1+u$. Otherwise $z\le z+a<1$, and canceling common factors gives $1-a/r\le e^{-a/r}$.

To justify expectation for arbitrary laws, sample all independent sizes and an independent policy seed in advance. Assume the rule is measurable in its observations and the seed. Give each item a coefficient $C_i$ equal to zero if it is never attempted and $c(z+a_i,r)$ just before insertion otherwise. This is a measurable function of the seed and the sizes other than $S_i$. Indeed, running the policy with the size of item $i$ fixed at zero gives exactly the same decision to attempt $i$ and the same state up to that time. Thus $C_i$ is independent of $S_i$. Summing the pointwise bounds along a run telescopes, assigning final potential zero after overflow and $F$ at a voluntary stop or exhaustion. The final potential dominates the sum of the synthetic values retained. The expected contribution from each correction is $\mathbb E C_i(a_i p_i-\mu_i)\le0$. All terms are bounded for a fixed finite instance. Therefore $\sum_i a_i b_i\le F(0,1)=C$, with $b_i$ the probability that $i$ was inserted and play ended without overflow.

Since retention implies $S_i\le1$, $b_i\le p_i$. The vector $y_i=b_i/p_i$ for $p_i>0$, zero otherwise, lies in the unit cube, has cost $\sum_i \mu_i y_i=\sum_i a_i b_i\le C$, and has objective exactly $\sum_i v_i b_i$. Thus the expected payoff is at most $\Phi(C)$, and scaling $y$ by $1/C$ proves the result. Equivalently for any nonnegative dual prices $\lambda,u_i$ with $\lambda\mu_i+u_i\ge w_i$, the expected reward is at most $C\lambda+\sum_i u_i$. No duality theorem is needed.

**Sharpness.** For $k\ge2$, $q=1-1/k$, take $k$ independent Bernoulli sizes with parameter $1/k$ and values $1/k$. Also take a deterministic size-one item of value one and an independent item of value $k-1$ with size zero with probability $1/k$ and two otherwise. Every item has $w_i=\mu_i$, so $\Phi(1)=1$. Insert Bernoulli items until the first one or exhaustion. At a one, try the last random item, guaranteeing conditional expectation at least $q$. With all zeros, add the deterministic unit item and collect two. The total expected value is at least $q(1-q^k)+2q^k\to1+1/e$.

**Why a different example is needed.** For the source's identical Bernoulli items alone, with $n\ge k$ and parameter $1/k$, optimal value is $q^{k-1}+2q^k-q^n$. Before the first one insertion is always safe. After the first one, with $t$ items inserted, trying to reach $u\in[t,n]$ pays $u q^{u-t}/k$ in expectation. This is maximal at $u=\max(k,t)$ by consecutive ratios. Exactly one success among the first $k$ pays one, with probability $q^{k-1}$. No successes pays a conditional $2-q^{n-k}$ by the truncated geometric waiting time. Two or more successes pay zero. For $n/k\to\infty$ the limit is $3/e$. In Appendix A.1 around (15), a second one before the threshold invalidates the attempted count as a measure of retained value.

**Nonadaptive comparison.** The three candidates in the source's §4.1 suffice. They are the density prefix ending just before cumulative mass first exceeds $1/2$, the crossing item alone, and the prefix with that item. Take the entire list if there is no crossing. Sort by $w_i/\mu_i$, putting zero costs first. Let $u=\varphi^{-2}, v=\varphi^{-1}, d=uv=\varphi^{-3}$, $\varphi=(1+\sqrt5)/2$. A prefix of mass $m$ has effective value at least $\min(1,m)\Phi(1)$ by fractional greedy ordering. If either candidate prefix has $m\in[u,v]$, its expected reward is at least $(1-m)m\Phi(1)\ge d\Phi(1)$ since overflow implies total truncated size at least one. If the full list has mass below $u$, take it. Otherwise a jump from below $u$ to above $v$ either gives an item of effective value at least $d\Phi(1)$, or the preceding prefix has value at least $(v-d)\Phi(1)=u\Phi(1)$ and success probability at least $v$. Taking the best lower bound gives a nonadaptive guarantee $C\varphi^3<5.795$ relative to adaptive reward. This does not determine the exact adaptivity gap.
