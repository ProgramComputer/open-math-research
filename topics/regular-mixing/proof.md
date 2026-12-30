# Why a single floor word suffices

The [paper, Theorem 1](paper.pdf#page=2) gives a standalone proof by closing words into cycles. Sections 2–4 establish the optimum for schedules. Section 5 completes the separate threshold argument. Here is how the [Lean proof](lean/Resolution.lean) obtains the schedule result by finite estimates.

## Start from the actual state probabilities

Write $p$ for the first state's probability. If the rule has first-column probabilities $u,v$, the next value is $pu+(1-p)v$. For any common action sequence, the distance between two initial probabilities decays at least geometrically, with ratio $\rho=\max_j |u_j-v_j|<1$. The expected one-step rewards are affine. If $D$ bounds their absolute slopes, changing the initial probability changes every cumulative reward by at most $D/(1-\rho)$. See [Laws](lean/Laws.lean).

For rules $W,R$ with fixed points $s,t$ substitute $p=s+(t-s)x$, starting at $x=0$. Their updates are $x\mapsto ax$ and $x\mapsto1-b+bx$. The substitution works even when $s=t$, since we never divide by the difference. Subtract a multiple of the change in $x$ from the reward so that $R$ pays a constant $B$ and $W$ pays $A+\lambda x$. The difference in totals telescopes to a bounded endpoint. See [Normalize](lean/Normalize.lean).

## Cases with a periodic optimizer

* If $\lambda\le0$, add $-\lambda/(2(1-a))$ times the change in $(1-x)^2$ to each reward. The adjusted payment is at most $\max(A,B)$ on either rule. The better pure rule attains that mean. See [Pure](lean/Pure.lean).
* For $\lambda>0$ and both slopes nonpositive, put $M=(1-b)/(1-ab)$. The invariant interval $[aM,M]$ contains zero. A linear potential bounds the mean by the largest of $A,B,(A+B+\lambda M)/2$. The alternating cycle realizes the last term. See [Alternation](lean/Alternation.lean).
* With $a\le0\le b$, let $z$ be the state just before $W$ and let $L$ copies of $R$ follow that $W$. The state just before the next $W$ is $x=1-b^L(1-az)$. Compare it with $\phi_L=(1-b^L)/(1-ab^L)$, the value for constant gaps. [MixedStep](lean/MixedStep.lean) gives

$$
x-\phi_L\le \frac{a}{2(1-a)}\big((1-x)^2-(1-z)^2\big).
$$

This telescopes across the completed gaps. The pure $R$ mean covers an unfinished run of $R$ actions. Thus the optimum is the maximum of $B$ and the repeated-gap means $(A+\lambda\phi_L+LB)/(L+1)$, which tend to $B$. See [Mixed](lean/Mixed.lean). When the rule labels are reversed, one initial letter restores the exact zero-phase convention. See [Coding](lean/Coding.lean) and [Reorder](lean/Reorder.lean).

## Nonnegative slopes and positive coefficient

Set $z_i=1-x_i$ and let $w_i$ be the indicator of $W$. Put $s_i=b+(a-b)w_i$. The recurrence is $z_{i+1}=s_i z_i+(1-a)w_i$. Once the number of first actions is known, the only remaining cost to minimize is the sum of $w_i z_i$.

### Finite window costs

For each window start $i$, initialize $(P_0,D_0,C_0)=(1,0,0)$. On appending $w=w_{i+k}$ update by

$$
P_{k+1}=s_{i+k}P_k,\qquad D_{k+1}=bD_k+wP_k,\qquad C_{k+1}=bC_k+wD_k.
$$

These three statistics depend only on the window length and count of ones. Indeed a zero multiplies all three by $b$, so it commutes with the other update. Compare appending a one with appending a zero. The successive differences in count of $D_{k+1}$ and $C_{k+1}$ are $P_k$ and $D_k$ respectively. Since $P_k\ge0$, each $C_k$ is convex on its integer domain. See [Windows](lean/Windows.lean).

For $k\ge1$ and a target frequency $\theta$, the affine chord through the counts bracketing $k\theta$ lies below all integer costs. At an integer use either adjacent chord in the domain. Counts in the floor word lie on this chord at every start. The sum of the first $n$ sliding counts differs from $k$ times the number of ones in the prefix by at most $k^2$ by [Sliding](lean/Sliding.lean). Thus the chord gives an affine lower bound up to a bounded boundary term, tight on the floor word. See [WindowChord](lean/WindowChord.lean).

### Recovering the true cost

At each window start set

$$
R_k(i)=(z_iP_k+b(1-a)D_k)w_{i+k},\qquad
F_k(i)=R_k(i)+(1-a)(1-b)C_{k+1}.
$$

Then $F_0(i)=w_i z_i$. Updating at the left edge gives $R_k(i+1)=(z_i P_{k+1}+(1-a)D_{k+1})w_{i+k+1}$. Substitute the recurrence for $C_{k+2}$ to obtain

$$
F_k(i)=F_{k+1}(i)+(1-a)(1-b)^2C_{k+1}+R_k(i)-R_k(i+1).
$$

The last difference costs only two endpoints when summed over starts. Choose $\max(a,b)<r<1$ and $c=1/(r-b)$. Induction in the three updates gives bounds $r^k,cr^k,c^2r^k$ respectively since $bc+1=rc$. Hence $|F_k|\le(1+c+c^2)r^k$. Truncation at a fixed length gives arbitrarily small error per step, plus a bounded total endpoint error independent of the word. See [WindowShift](lean/WindowShift.lean), [Decay](lean/Decay.lean), [Residual](lean/Residual.lean) and [Optimization](lean/Optimization.lean).

### Selecting a frequency without compactness of the policy space

For reward $S$ and prefix count $X$ call $(u,v)$ feasible if $S\le uX+nv+O(1)$ uniformly. The preceding estimates give a feasible line at each frequency whose value there is approached from below by that floor word within any requested tolerance per step. Let $G$ be the infimum of the feasible constant bounds. It is finite by bounded rewards.

We need one $\theta\in[0,1]$ satisfying $u\theta+v\ge G$ for every feasible line. A positive slope requires $\theta\ge(G-v)/u$, a negative slope the reverse. Every lower endpoint is at most every upper endpoint. Otherwise a convex combination cancelling the slopes gives a feasible constant below $G$. Since $0\le X\le n$, the lower endpoints are at most one and the upper endpoints at least zero. Take the supremum of zero and the lower endpoints. The tight bounds at this frequency prove attainment, and constant bounds arbitrarily close to $G$ control every competitor. See [Envelope](lean/Envelope.lean).

Finally [CompareRegular](lean/CompareRegular.lean) transfers the result to the independently written model with two full stochastic matrices. The frequency that produces the word also witnesses the strict block discrepancy. [BoundedMeans](lean/BoundedMeans.lean) gives a common lower bound for every positive-horizon average. [Resolution](lean/Resolution.lean) absorbs the bounded errors into the tolerance and proves convergence and optimality with the limit inferior defined as the supremum of eventual lower bounds.
