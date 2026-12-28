# Independent reconstruction of the AC allocation counterexample

**Verdict.** The two population curves disprove local Lipschitz continuity of the aggregate allocation in the stated AC model. Both inputs approach the same strictly positive population. They differ by less than $t^2$ in the maximum norm, while one aggregate component differs by more than $288t/4847$ for $0<t\le 1/100$. The model fails the all-populations hypothesis of Lemma 3.1(ii).

This is an agent-assisted independent reconstruction. I received the network, voltage and population curves and parameter values. I derived the balances, optimality certificate and comparison directly from the journal definitions, without reading the proposed argument. This review covers the mathematics and [exact arithmetic](reproduce.py). Blind manuscript review and Lean or Rocq verification are outside its scope.

## Scope checked against the original

Angelos Aveklouris, Maria Vlasiou and Bert Zwart, [*A Fluid Model of an Electric Vehicle Charging Network*](https://doi.org/10.1287/stsy.2021.0084), *Stochastic Systems* **12** (2022), 151–180. I checked the [charging rule and AC model, §§2.4–2.4.1, pp. 154–156](https://ris.utwente.nl/ws/portalfiles/portal/283186164/stsy.2021.0084.pdf#page=5) and the [conjecture following Lemma 3.1, §3, p. 158](https://ris.utwente.nl/ws/portalfiles/portal/283186164/stsy.2021.0084.pdf#page=9).

The question concerns the aggregate optimizer $\Lambda(z)$ of (2.7) on the positive orthant, without the extra strict complementarity hypothesis in Lemma 3.1(ii). Section 2.1 uses the maximum norm. For one class, the physical charging rate is $p_i=\Lambda_i/z_i$. The fluid input $z$ can have real coordinates. Neither arrival processes nor a choice of stochastic trajectory enter this static question.

The edges $01,12,23,24$ each have resistance $1$. Their reactances are $1/2,1,1,1$ in that order. The Section 3 ratios $r/x$ are $2,1,1,1$, hence nonincreasing along every path. Set $V_0=18$. The diagonal lower bounds are $(196,100,64,64)$ and upper bounds are all $324$. Thus the squared feeder voltage lies between each pair of bounds. The station and parking limits are $100$ and the rate cap is $1$. The utility $2\sqrt p$ is strictly increasing, strictly concave, twice differentiable on the positive axis and has infinite right derivative at zero. The objective in (2.7) is

$$
F_z(\Lambda)=2\sum_{i=1}^4\sqrt{z_i\Lambda_i}, \qquad
0\le\Lambda_i\le\min(100,z_i).
$$

## Recovery from the subtree equations

Write $D_i=W_{ii}$ and $U_i=W_{\pi(i),i}$ for the edge from the parent $\pi(i)$. Each subtree in (2.4) counts only its internal edges. At a leaf, (2.3) gives $\Lambda_i=U_i-D_i$. The loss combination charged by node 2 on each child edge is $D_2-2U_i+D_i$. For node 1 the factor on each of the three internal edges is $(1+1/2)/2=3/4$. Therefore, after subtracting the child powers,

$$
\begin{aligned}
\Lambda_1&=U_1-\tfrac74D_1+\tfrac12U_2+\tfrac34D_2
-\tfrac12(U_3+U_4)+\tfrac14(D_3+D_4),\\
\Lambda_2&=U_2-3D_2+U_3+U_4,\\
\Lambda_3&=U_3-D_3,\qquad \Lambda_4=U_4-D_4 .
\end{aligned}
$$

The checker obtains this linear map through a bottom-up evaluation of both loss sums. With $V=(18,14,10,9+4s,9-4s)$ set $D_i=V_i^2$ and $U_i=V_{\pi(i)}V_i$. Every edge block is positive semidefinite of rank one. The resulting powers are

$$
L(s)=(9/2+8s^2,\ 20,\ 9-32s-16s^2,\ 9+32s-16s^2).
$$

Let $q(y)=\frac65(1-y)(1+fy)$ and put $q_3=q(s)$, $q_4=q(-s)$. Use $z_1=L_1$, $z_2=L_2$ and $z_i=L_i q_i^2$ for the leaves. For both choices of $(f,s)$ below and $0\le t\le 1/100$, all powers are positive, both $q_i>1$, and all populations are below $100$. Only nodes 1 and 2 attain their rate caps, and only their lower voltage bounds bind. This verifies feasibility even for the rank-constrained (2.5).

## Optimality and uniqueness

At $L$ the utility gradient in the aggregate variables is $(1,1,q_3,q_4)$. Subtract nonnegative prices for the two active rate caps to obtain $w=(a,b,q_3,q_4)$ with $a,b\le 1$. It suffices to prove that $L$ maximizes $w\cdot\Lambda$ over the voltage constraints. The two discarded linear terms are already maximized at the caps.

For this purpose let $C_i$ be the coefficient of $U_i$ in $w\cdot\Lambda$. In edge order the coefficients are

$$
C=(a,\ a/2+b,\ -a/2+b+q_3,\ -a/2+b+q_4).
$$

Each competing positive semidefinite edge block satisfies, with $j=\pi(i)$,

$$
U_i'\le \frac{V_i}{2V_j}D_j'+\frac{V_j}{2V_i}D_i'.
$$

This follows by evaluating the block on $(V_i,-V_j)$, and equality holds at the proposed voltages. If all $C_i$ are positive, substituting these bounds gives a linear upper bound in the diagonals. Its coefficient at $D_i'$ is $H_i/(2V_i)$, where $H_i$ is the partial derivative of $w\cdot L$ with respect to $V_i$ on the rank-one manifold, **holding $w$ fixed**. Indeed, each term $C_i V_j V_i$ contributes $C_i V_j$ to that derivative, and each diagonal term contributes twice its coefficient times $V_i$.

The leaf diagonals are interior. To remove them from the upper bound, set $H_3=H_4=0$. Differentiating the recovered linear map gives

$$
(-1/2\pm 2s)a+10b=8(1\pm s)q(\pm s).
$$

The determinant is $40s$. Solving for $s>0$ and extending by continuity gives

$$
a=\frac{24f}{5}(1-s^2),\qquad b=\frac{24+6f}{25}(1-s^2).
$$

The remaining derivatives are

$$
H_1=-26a+10b,\qquad H_2=13a-28b+(9+4s)q_3+(9-4s)q_4 .
$$

| $f$ | $a(0)$ | $b(0)$ | $H_1(0)$ | $H_2(0)$ |
| --- | --- | --- | --- | --- |
| $9/100$ | $54/125$ | $1227/1250$ | $-177/125$ | $-168/625$ |
| $17/200$ | $51/125$ | $2451/2500$ | $-201/250$ | $-342/625$ |

The signs persist for small $s$. The checker certifies $0<a,b<1$, $C_i>0$ and $H_1,H_2<0$ on the full comparison interval. Thus the diagonal upper bound is maximized at the two lower limits. It follows that $L$ maximizes the original objective by its concave tangent inequality. Strict concavity gives a strict loss for any different aggregate. Equality also requires equality in every edge inequality. A positive semidefinite block attaining equality annihilates $(V_i,-V_j)$. Starting from fixed $D_0=324$ this fixes both $U_i$ and $D_i$ successively. Thus the optimal edge blocks on these curves are unique as well. No general relaxation exactness result is needed.

## Failure of a two-point Lipschitz estimate

Take $A$ with $(f,s)=(9/100,t)$ and $B$ with $(f,s)=(17/200,\rho t)$, where $\rho=4838/4847$. Both populations approach $(9/2,20,324/25,324/25)$. The derivative of $z_3$ with respect to $s$ at zero is $\frac{36}{25}(-50+18f)$, with the opposite sign at node 4. The choice of $\rho$ matches these derivatives with respect to $t$. The derivatives of $z_1$ and $z_2$ vanish at zero on both curves. Consequently the input difference is $O(t^2)$. Its first component $8(1-\rho^2)t^2$ is positive. The third power difference satisfies

$$
L_3(\rho t)-L_3(t)=\frac{288}{4847}t+16(1-\rho^2)t^2 .
$$

The ratio of maximum norms diverges. Both inputs eventually lie in every neighborhood of the common population, so this rules out local Lipschitz continuity there and global Lipschitz continuity. The comparison is between two moving inputs. It does not disprove continuity, a one-point bound relative to the limiting input, or uniqueness of a fluid trajectory.

## Why Lemma 3.1(ii) has a different hypothesis

The determinant multipliers along the two families can be taken as $C_i/(2V_{\pi(i)}V_i)>0$. At $s=0$ the leaf equations coincide, so the dual prices are nonunique. In fact $b=24/25+a/20$, and $H_1,H_2\le0$ force $32/85\le a\le66/145$. The failure of the two-point estimate cannot be attributed to a vanishing determinant multiplier at that input.

The journal condition ranges over **every** positive population. In the same network take $V=(18,15,13,25/2,25/2)$ and $z=L=(129/8,13,25/4,25/4)$. The rank-one point maximizes every component at its rate cap. All nonroot voltage bounds are slack. The voltage Jacobian along rank-one blocks is

$$
\frac{\partial L}{\partial (V_1,V_2,V_3,V_4)}
=\begin{pmatrix}
-28&29/2&-1/4&-1/4\\
13&-38&13&13\\
0&25/2&-12&0\\
0&25/2&0&-12
\end{pmatrix},
\qquad \det=17847.
$$

After eliminating the balance equations, restrict the stationarity identity to the rank-one manifold. The determinants vanish identically there. Writing $J$ for this Jacobian and $\beta$ for the four rate-cap prices, stationarity gives $J^\top(\nabla F_z(L)-\beta)=0$. Invertibility forces this effective price vector to vanish. Stationarity in each $U_i$ then forces its determinant multiplier to vanish since $2U_i>0$.

Nor can another optimal choice of edge blocks restore all positive multipliers. Such a choice would bind every determinant. Each $U_i$ is positive by (2.3)–(2.4), the positive lower diagonal bounds and nonnegative losses. The stationarity identity at that choice, paired with the displacement to the displayed optimum with the same aggregate, has zero objective change to first order. Each active inequality contributes a nonpositive term, since the determinant gradients at rank-one blocks give the supporting inequalities above. Positive multipliers would force equality on every edge and hence the very same blocks. This contradicts the zero multipliers just derived.

## Reproduction

Use Python 3.8 or newer with the standard library and assertions enabled. From this directory run

~~~sh
python3 reproduce.py
~~~

The script evaluates subtree powers, differentiates via the linear balance map, solves for the cap-adjusted prices and verifies the signs in rational polynomial arithmetic. For a polynomial $\sum_j c_j t^j$ it bounds the absolute tail from degree $k$, divided by $t^k$, by $\sum_{j\ge k}|c_j|100^{k-j}$ on $0<t\le1/100$. At $k=2$ this gives an upper bound strictly below $1$ for every population difference divided by $t^2$. It also checks the auxiliary input and determinant. The run on Python 3.13.5 ended with `All exact checks passed.` The report supplies the optimality proof and its connection to the journal conjecture.
