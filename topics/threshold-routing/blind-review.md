# Independent blind review of threshold admission

**Agent-assisted mathematical and readability review, 29 December 2026.** I examined the primary source and built a separate finite model before reading the anonymous argument “Threshold admission under forced priority routing” (equations (1)–(7), Lemmas 1–5). I had no part in developing that argument. I reviewed the initial draft and its added Bellman section, recording my mathematical judgment before inspecting any formal statement.

**Verdict.** The extended argument proves the threshold-policy existence conjecture for both infinite-horizon criteria. I found no gap in the structural proof. The original draft left the existence of a solution of its restricted Bellman equations and the verification of optimality implicit. The added section resolves this concern. The threshold may depend on the criterion. The argument gives no finite-horizon theorem, uniqueness assertion, or claim that every optimal choice at ties is monotone.

## Comparison with the original problem

I checked K. C. Chong, S. G. Henderson and M. E. Lewis, [Two-Class Routing with Admission Control and Strict Priorities](https://doi.org/10.1017/S0269964817000195), *Probability in the Engineering and Informational Sciences* **32** (2018), 163–178. I used the [25 November 2016 author copy](https://people.orie.cornell.edu/shane/pubs/chohenlew17.pdf#page=4), §3, pp. 4–6, §4, pp. 7–8, [§5.2, pp. 11–13](https://people.orie.cornell.edu/shane/pubs/chohenlew17.pdf#page=11), and [§7, pp. 15–16](https://people.orie.cornell.edu/shane/pubs/chohenlew17.pdf#page=15). The [13 April 2017 author copy](https://people.orie.cornell.edu/melewis/pubs/strict-priority.pdf#page=11) also states the conjecture in prose. I checked the publication metadata with the publisher and used the dated copies for the mathematical text.

In the paper's notation $P=R_{HA}$, $q=R_{HB}$, $r=R_L$ and $P\ge r>q\ge0$. A high arrival must take A if free, then B if free, with loss only at capacity. A low arrival may be rejected. The original uniformized MDP assigns an admitted low arrival to B when possible. The draft proves that this remains optimal even if A is allowed as an alternative. When B is full, the paper's admission comparison at $i<a$ is

$$
\alpha\big(v_\alpha(i,b)-v_\alpha(i+1,b)\big)\le r
$$

with bias in place of the discounted continuation value for average reward. This follows from §3, equation (3). In the 2016 copy equation (10) repeats the same inequality on both sides. The threshold interpretation comes from §§5.2, 5.2.2 and 7. With ties allowed, it suffices to exclude strict rejection followed by strict acceptance as $i$ increases. The paper's last accepted index is $t-1$ when the draft uses $i<t$. This includes rejecting all A assignments and accepting all feasible A assignments. Allowing rejection of high arrivals as in Proposition 5.5 would change the model. The proof never does this.

## Bellman reduction and verification

Divide the arrival rates by the positive common service rate. Then $h,l\ge0$ and $\Lambda=h+l+a+b$. Assume $\Lambda>0$ for uniformization. The completely null system can be treated separately with zero value. In the restricted problem the one-step operator is a contraction with constant $\alpha<1$ in the maximum norm. Iterating its one-step inequality along a policy makes the discounted terminal term tend to zero. Choosing maximizing actions achieves equality. At $\alpha=0$ a myopic stationary rule suffices. For $0<\alpha<1$, multiply the fixed-point equation by $\Lambda$ and cancel $(a+b-i-j)V_{ij}$ on the right. As $V=\alpha v_\alpha$, the coefficient becomes $\Lambda(1-\alpha)/\alpha+h+l+i+j$, exactly (1).

For the average criterion the revised proof avoids assuming irreducibility of arbitrary policies. Put $m=a+b>0$. In each block of $m$ epochs one can insist on departures until empty. With initial occupancy $k\le m$ this has probability $k!/\Lambda^k\ge\Lambda^{-m}$. Thus the hitting time $\tau$ of the empty state has mean at most $m\Lambda^m$ under every policy. For $m=0$ there is just one state.

For a stationary optimal discounted policy in the restricted model, decompose the return at $\tau$. The accumulated reward up to $\tau$ is bounded above by $P\tau$, and the discount loss on the continuation value is bounded by $(1-\alpha^\tau)P/(1-\alpha)\le P\tau$. Hence

$$
|v_\alpha(s)-v_\alpha(0,0)|\le Pm\Lambda^m.
$$

This also proves the reverse comparison using only stationary discounted optimality. The common subsequence of centered vectors and scalars exists by boundedness in fixed finite dimension. Subtracting the constant from $V$ contributes exactly $\delta\alpha v_\alpha(0,0)=\Lambda(1-\alpha)v_\alpha(0,0)$ on the left of (1). Continuity of the finite maximum yields (1) with $\delta=0$ and limiting scalar $c$. Lemma 1 makes the same equation valid for unrestricted low actions. For any policy with single-step reward $Y_k$,

$$
\mathbb E\sum_{k=0}^{n-1}Y_k
\le n c/\Lambda+V(s)-\mathbb E V(S_n).
$$

Equality holds for the selected threshold rule. The bounded bias difference divided by $n$ vanishes. This proves optimality even against the upper limit of competitors' expected averages without assuming every nonstationary policy has a limiting average.

## Structural checks

1. In the vertical comparison the additional B departure gives the extra unit in $\rho=1+\delta$. At the final B step, with A available, the low-arrival term is $r+V_{ib}-\max(V_{ib},r+V_{i+1,b})=\min(r,A_{ib})$. At full A the last high and low contributions are $q$ and $r$. These boundary values support the maximum argument for $B\le r$. For the exchange difference $G$, one extra departure on each side has the same successor. The two arrival boundaries are $K$ and $(A_{ib}-r)^+$. The lower bound follows first. Then $G_{i,b-1}=A_{ib}-B_{i+1,b-1}\ge G_{i,b}$, so a large top boundary value cannot evade the upper maximum argument. The low reward advantage over rejection on B is $r-B_{ij}$, and that over taking A is $G_{ij}$.

2. Subtracting consecutive equations for $G$ adds one unit to the diagonal for $D$ through the extra departure. The right boundary difference is zero wherever needed. The top difference is nonnegative by the previous step. Hence the minimum argument proves that $G$ is nonincreasing in B occupancy. All uses of $b-1$ and $b-2$ require the associated rows to exist. For $b=0$ these comparisons are vacuous.

3. The function $T$ makes the sources on the left part of the grid vanish away from the bottom. Since $r>0$, the first backward difference is positive when $b>0$. Inductively the numerator increases and the denominator decreases at each backward step. Thus $-h d_j$ increases weakly upwards. At the top the low-arrival difference is $A_{ib}+m(X_{ib})-m(X_{i+1,b})$, with $m(x)=(-x)^+$. Its secant gives the required $\theta_i$ with the stated sign. For equal inputs use $\theta_i=0$. At $i=a-1$ the full-state value contributes no positive part because $P-r\ge0$. The residual in (5) is $-\rho r+b d_{b-1}$, with the last term omitted for $b=0$.

4. At the right edge $B_{a-1,j}=X_{a-1,j}+T_j-G_{a-1,j}$. The constant contribution from $K$ equals $(\rho+a)K$. The profile contributes $-\rho T_j-(h+l)d_j+jd_{j-1}=-R_j-hd_j$. The last upward arrival correction is $hq+lr-(h+l)q=l(r-q)$. This also handles $b=1$, where the correction and the bottom residual coexist. Each term in (7) is nondecreasing upwards. The corner itself is nonnegative.

5. All noncorner recurrences have a coefficient excess $\rho>0$. A strictly positive vertex with nonpositive source has a strictly larger neighbor with positive weight. The analogous strictly decreasing path starts at a negative vertex. Finite strict progress ensures termination. Positive endpoints are on the right, possibly the corner. Negative endpoints are at the bottom or on the right strictly below the positive endpoint. The paths cannot share a vertex.

I checked the crossing count independently. At adjacent horizontal off-path vertices, only the left column could change the count, and such a crossing visits the left vertex. For a vertical pair $(x,y),(x,y+1)$ sum conservation in row $y+1$ over columns $0$ through $x-1$. There is no endpoint there, and horizontal escape would use $(x,y+1)$. This identifies the two counts, including when $x=0$ or $x=a$. The prepended edge contributes one at the negative start. The analogous sum over row zero gives zero at an off-path bottom vertex. At a right-edge vertex below the positive end, the total signed crossings vanish because both endpoints are above the level, and any omitted last-column crossing would visit the vertex itself. The contradiction persists for paths that revisit the boundary and for a single row. Choosing the first strict rejection therefore gives a valid threshold, with either action allowed at ties.

## Independent finite checks

I first solved the unrestricted model by exact rational policy iteration in `independent.py`. It starts by rejecting low arrivals. Each available low routing decision competes separately with rejection. The calculation checks the original one-step equations after solving for the value or gain and normalized bias. The command `python3 -B independent.py` checked 1,800 parameter combinations, including four models with exact ties in A admission. It also reproduced all five reported values of Example 5.1 to the printed precision, with strict rejection in both boundary states. The test includes zero capacities, individual zero arrival rates, $P=r$, $q=0$, and $\alpha=0$.

After reading the argument I used `python3 -B residuals.py` to substitute those independently obtained values into the proposed identities for positive discount factors and the average criterion. The checks passed on 1,351 models and 8,187 states including Example 5.1. The scripts enumerate the parameters explicitly and need only the Python standard library. These are regression checks. The proof is independent of their finite range.

## Readability and publication

The main barrier is the purpose of the profile and the auxiliary right column. Before introducing them, explain that the desired cutoff only compares signs along the top. A strict inversion would generate two paths to oppositely ordered boundary sources. The backward recurrence is chosen to cancel every source above the bottom in the genuine A columns, and the additional column turns the forced change in routing into an ordered source. A small labeled grid would help distinguish the artificial right edge from actual admission decisions. Give the domain $i<a$ explicitly for the top admission test and state the empty-row conventions. Retain the added Bellman argument. These changes improve the proof's self-contained presentation without altering its conclusion.
# Formal statement comparison after the blind review

**Agent-assisted scope check, 29 December 2026.** I inspected `RoutingClaim.lean` after recording the independent mathematical judgment in `report.md`. The reviewed file defines `Routing.Claim`. It includes no proof of that proposition. I have reviewed the intended mathematics of the source text only. No build, axiom inspection, export comparison or independent kernel replay was conducted in this check.

**Verdict.** The statement matches the existence conjecture for the two-action uniformized model in [Chong, Henderson and Lewis, §3, pp. 4–6](https://people.orie.cornell.edu/shane/pubs/chohenlew17.pdf#page=4) and [§5.2, pp. 11–13](https://people.orie.cornell.edu/shane/pubs/chohenlew17.pdf#page=11). A proof of this exact statement would cover both requested criteria under the paper's policy definition. The extra comparison with low-priority assignments to A when B is free in the written proof lies outside this formal statement.

- `System` allows nonnegative integer capacities, nonnegative normalized arrival rates, a strictly positive uniformization rate and $0\le q<r\le P$. The common service rate has been scaled to one. The all-zero rate and capacity case has no uniformized step.
- `high` implements compulsory A-first admission and the B fallback. `low` implements the paper's Boolean decision with B-first routing on acceptance, including rejection even if B is free. At full occupancy the two Boolean values coincide, so the redundant action gives no extra power. `step` includes both service completions and the idle-clock self-loop. Every next state from a valid state is valid. At a zero coordinate the predecessor term has zero coefficient.
- `Policy` describes deterministic state-dependent decisions indexed by epoch, exactly as in the paper. It does not quantify over randomized or arbitrary history-dependent rules. `total` shifts the decision sequence by one epoch and discounts continuation only, leaving the current reward unscaled. This yields the truncated expected reward in §3.
- `score` uses $\alpha=1$ exclusively for the average. The convention for division at $n=0$ has no effect on the eventual inequality. The threshold is stationary and chosen before the initial state. With $t\le a$ it admits in precisely the first $t$ feasible A states when B is full.
- In `optimal` the upper bound quantifies over all policies, including the selected threshold. Together the two bounds imply convergence for the threshold and a uniform asymptotic upper bound on competitors, even if a competitor has no limiting average. This is stronger than comparison with fixed limiting competitors. It gives no finite-horizon optimality assertion. The witness value may depend on the initial state, which suffices for the existence conjecture. A claim of a common average gain across states would require an additional conclusion.
