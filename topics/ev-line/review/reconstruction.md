# Independent reconstruction of the line-network counterexample

**Agent-assisted mathematical review for [issue 814](https://github.com/ProgramComputer/open-math-research/issues/814), 27 December 2026.** I received the grid, counts and proposed voltages. I reconstructed the rates and supporting inequalities from the cited equations and compared the original claim with the proposed Lean statement. I did not use the proof author's calculations or proof code. This review covers the mathematics and source correspondence. This reconstruction is separate from blind review of the manuscript and compiled theorem.

**Verdict.** The proposed counterexample disproves the line-network conjecture as stated. Under a single admissible utility on a fixed path, every station gains uncharged vehicles, yet the optimal rate per vehicle at the last station increases by $6640/20449$. The proof below compares each allocation with every real feasible competitor in the relaxed program. Both witnesses satisfy the original rank constraints. The counterexample uses different voltage floors at stations 1 and 3. It leaves the special case with one common floor undecided.

## The question and its scope

Angelos Aveklouris, Maria Vlasiou and Bert Zwart ask whether increasing the vector of uncharged vehicle counts can ever increase an individual charging rate on a line under their simplified AC model. Their [arXiv:2004.05637v1, Definition 6.1 and following paragraph, p. 12](https://arxiv.org/pdf/2004.05637v1#page=12), submitted 12 April 2020, requires

$$
0<y\le z \quad\Longrightarrow\quad p_{ij}(y)\ge p_{ij}(z)\quad\text{for every station }i\text{ and class }j.
$$

The order is coordinatewise. Section 2.4 defines $p_{ij}$ as power **per uncharged vehicle**. The aggregate load is $z_{ij}p_{ij}$. This is a property of the optimizer as a function of the population. It requires no dynamical trajectory between the two states. The conjecture is repeated at [the start of Section 6.1, p. 13](https://arxiv.org/pdf/2004.05637v1#page=13).

I checked these distinctions against the sources.

- **Priority.** Aveklouris, Vlasiou and Zwart already proposed a broader AC monotonicity assertion in [arXiv:1711.05561v1, 15 November 2017, Definition 2 and following paragraph, p. 5](https://arxiv.org/pdf/1711.05561v1#page=5). The corresponding passage in [v3, 16 January 2019, p. 5](https://arxiv.org/pdf/1711.05561v3#page=5) retains the definition and omits that assertion. The separate conjecture following the convergence proposition concerns a different conclusion.
- **Line case.** Aveklouris's dissertation, *Layered stochastic networks with limited resources* (TU Eindhoven, 28 January 2020), explicitly poses the line question at [Definition 5.6.1, printed p. 135](https://pure.tue.nl/ws/portalfiles/portal/145233555/20200128_Aveklouris.pdf#page=146). [Section 5.12, pp. 172–174](https://pure.tue.nl/ws/portalfiles/portal/145233555/20200128_Aveklouris.pdf#page=183) treats one feeder and two load nodes with one class, setting aside the individual caps. Here there are three load nodes. Remark 5.4 suggests extending the proof by studying single-coordinate increments. A chain of unit increments from $y$ to $z$ would also imply the required endpoint inequality if every step were monotone.
- **Earlier negative example.** [Dissertation Section 5.6.1, pp. 137–138](https://pure.tue.nl/ws/portalfiles/portal/145233555/20200128_Aveklouris.pdf#page=148) and [the 2020 preprint, pp. 13–14](https://arxiv.org/pdf/2004.05637v1#page=13) use a feeder, a load and two children of that load. Their numerical example has a common voltage floor and proportional fairness. Its branching topology excludes it from the line case.
- **Voltage limits.** [Equations (2.5) and (2.6), pp. 5–6](https://arxiv.org/pdf/2004.05637v1#page=5) and [dissertation equations (5.5) and (5.6), p. 126](https://pure.tue.nl/ws/portalfiles/portal/145233555/20200128_Aveklouris.pdf#page=137) use indexed bounds with $`0<\underline{\upsilon}_k\le W_{00}\le\overline{\upsilon}_k`$. Neither statement of the line conjecture adds an equality between stations. The dissertation explicitly introduces equal lower bounds for the remainder of **Chapter 6** under [Notational Conventions, p. 176](https://pure.tue.nl/ws/portalfiles/portal/145233555/20200128_Aveklouris.pdf#page=187). The question belongs to Chapter 5. Likewise [the 2017 preprint, Proposition 1, p. 4](https://arxiv.org/pdf/1711.05561v1#page=4) makes equality an explicit hypothesis of a separate linearized result.
- **Publication.** [The 2022 journal article, *Stochastic Systems* 12(2), 151–180](https://doi.org/10.1287/stsy.2021.0084), retains the charging model in Section 2.4, pp. 154–156. It omits the line-monotonicity conjecture. Use the dissertation and the dated 2020 preprint to identify the conjecture.

The result concerns the stated simplified AC model. It makes no claim about complex voltage angles, linearized Distflow, Lipschitz continuity, or convergence of fluid trajectories. In particular it does not contradict the conditional convergence result in Proposition 6.2.

## 1. Recovering the loads directly

Take the path $0,1,2,3$ with feeder voltage $V_0=238$ and resistance and reactance one on each edge. Each station has 2,000 parking spaces and a total power cap of 4,000. There is one vehicle class with rate cap 10. The lower bounds on the three squared voltages are $(216^2,192^2,192^2)$, and all upper bounds equal $238^2$. Use $u(s)=2\sqrt{s}$ for each station. This function increases strictly on $[0,\infty)$. For $0<t<1$ and distinct $x,y\ge0$, the difference between $tx+(1-t)y$ and $(t\sqrt{x}+(1-t)\sqrt{y})^2$ is $t(1-t)(\sqrt{x}-\sqrt{y})^2>0$, proving strict concavity including the endpoint. On $(0,\infty)$ the derivatives are $1/\sqrt{s}$ and $-1/(2s^{3/2})$. The first diverges at zero from the right.

Write $n$ for either population vector. For a feasible rate $q$ and edge matrices $W$ write $d_j=W_{jj}$, $c_j=W_{j-1,j}$ and $L_j=n_jq_j$. Thus $d_0=238^2$. For the edge entering $j$ the active and reactive losses in (2.4) both equal $(d_{j-1}-2c_j+d_j)/2$. Only edges **below** bus $j$ belong to its subtree. Consequently (2.3) gives

$$
c_j-d_j=\sum_{k=j}^3 L_k+\sum_{k=j+1}^3(d_{k-1}-2c_k+d_k).
$$

Subtracting the equation for $j+1$ from that for $j$ recovers the individual loads. The last equation stands alone. This gives the linear identity

$$
L(W)=(c_1+c_2-2d_1,\ c_2+c_3-2d_2,\ c_3-d_3).
$$

No rank condition has entered the calculation. To obtain each witness $W^{\ast}$, set $d_j^{\ast}=V_j^2$ and $c_j^{\ast}=V_{j-1}V_j$. Each resulting edge matrix is an outer product of a positive vector with itself. The matrices thus have rank one and are positive semidefinite. Substitution and division by $n_j$ give the candidate rates $p$.

| State | Population $n$ | Voltages $(V_1,V_2,V_3)$ | Loads $L(W^{\ast})$ | Rates $p$ |
| --- | --- | --- | --- | --- |
| $y$ | $(24,1560,484)$ | $(216,195,192)$ | $(216,3510,576)$ | $(9,9/4,144/121)$ |
| $z$ | $(147,1764,507)$ | $(216,196,192)$ | $(432,3136,768)$ | $(144/49,16/9,256/169)$ |

All three populations increase strictly and stay below their parking capacities. The rates and loads are positive and strictly below their caps. The voltage bounds hold, with lower bounds attained at 1 and 3. These facts verify feasibility in (2.5) and (2.6).

## 2. Certifying optimality for every feasible competitor

For each row fix its $n,V,W^{\ast},p$ and put $a_j=1/\sqrt{p_j}$. These weights measure the gain in utility per additional unit of **station load**. To prove optimality it suffices to maximize $a\cdot L(W)$. Indeed, for every nonnegative competitor $q$ and its feasible matrices $W$, completing a square gives the exact identity

$$
\sum_{j=1}^3 n_j\bigl(u(q_j)-u(p_j)\bigr)
=a\cdot\bigl(L(W)-L(W^{\ast})\bigr)
-\sum_{j=1}^3 n_ja_j(\sqrt{q_j}-\sqrt{p_j})^2.
$$

To bound the linear expression, evaluate each competitor's positive semidefinite edge matrix on the vector $(V_j,-V_{j-1})$, which lies in the kernel of the corresponding witness matrix. This gives a nonnegative linear form

$$
B_j(W)=V_j^2d_{j-1}-2V_{j-1}V_jc_j+V_{j-1}^2d_j\ge0,\qquad B_j(W^{\ast})=0.
$$

In $a\cdot L(W)$ the coefficients of $(c_1,c_2,c_3)$ are $m=(a_1,a_1+a_2,a_2+a_3)$. Set $b_j=m_j/(2V_{j-1}V_j)>0$. Adding $\sum_j b_j B_j(W)$ cancels every off-diagonal term. In detail,

$$
a\cdot L(W)+\sum_{j=1}^3 b_jB_j(W)=\sum_{i=0}^3 h_id_i,
$$

where

$$
\begin{aligned}
h_0 &= b_1V_1^2,\\
h_1 &= -2a_1+b_1V_0^2+b_2V_2^2,\\
h_2 &= -2a_2+b_2V_1^2+b_3V_3^2,\\
h_3 &= -a_3+b_3V_2^2.
\end{aligned}
$$

The exact coefficients are as follows.

| State | $a$ | $b$ | $(h_0,h_1,h_2,h_3)$ |
| --- | --- | --- | --- |
| $y$ | $(1/3,2/3,11/12)$ | $(1/308448,1/84240,19/898560)$ | $(18/119,-41/1296,0,-173/1536)$ |
| $z$ | $(7/12,3/4,13/16)$ | $(1/176256,1/63504,25/1204224)$ | $(9/34,-623/2592,0,-23/1536)$ |

The feeder term is constant. The coefficient at bus 2 vanishes. Both remaining coefficients are negative and the corresponding diagonals are bounded below by their witness values. Hence

$$
a\cdot\bigl(L(W)-L(W^{\ast})\bigr)
=h_1(d_1-d_1^{\ast})+h_3(d_3-d_3^{\ast})-\sum_{j=1}^3 b_jB_j(W)\le0.
$$

The square identity now proves global optimality of the reported rates for each population. Equality forces each $q_j=p_j$ because every $n_ja_j$ is positive. This comparison includes zero rates and every relaxed competitor. It also covers the rank-one program by inclusion, since the witnesses have rank one. No exactness theorem for relaxations or regularity hypothesis is needed.

We have established the strict reversal

$$
p_3(z)-p_3(y)=\frac{256}{169}-\frac{144}{121}=\frac{6640}{20449}>0.
$$

## 3. Why these witnesses require different floors

A uniform floor allowing the reported voltages could be at most $192^2$. Then decreasing $V_1$ by a small positive $\varepsilon$ with the other voltages fixed would be feasible. The rank-one formulas still define the new loads and all rate and load constraints have slack. The derivative of the objective with respect to $\varepsilon$ at zero is

$$
a_1(4V_1-V_0-V_2)-a_2V_2=-2V_1h_1.
$$

It equals $41/3$ at $y$ and $623/6$ at $z$. Both are positive, so these same witnesses would fail optimality with a common floor. This argument limits the scope of this example only.

## 4. Comparison with the proposed Lean statement

I read `EQuestion.lean`, SHA-256 `a02d215ab5107e881d5e0682736d7060ce0a70f99f630d52dd642864bfec9e58`. Its proposition `EV.Counterexample` suffices for the negative answer.

- `Valid` and `Population` impose the feeder and voltage bounds, positive capacities and positive integral counts within parking limits. Using integral counts narrows the allowed witnesses to a subset of the source's domain. It does not restrict competitors' rates.
- `Admissible` uses strict concavity, a common utility, ordinary two-sided difference quotients at positive arguments, and divergence of the first derivative at zero from the right. These conditions suffice for Section 2.4. The choice of values on negative inputs is immaterial.
- `loss` and `Balance` reproduce exactly the two equal losses and the three subtree equations above, with shared diagonal variables. `PSD` and `RankOne` use the determinant tests for real symmetric two-by-two matrices with positive diagonals. The off-diagonal signs cannot introduce nonphysical negative products in a feasible rank-one point. The losses are nonnegative by positive semidefiniteness, so the balances give $c_j\ge d_j>0$. Thus determinant zero gives $c_j=\sqrt{d_{j-1}}\sqrt{d_j}$ simultaneously on the path.
- `Feasible` includes (2.1), both bounds on each load diagonal, the balances and positive semidefiniteness. `value` uses per-vehicle rates weighted by population. `Optimal` requires a feasible rank-one witness and `Dominates` against both sets of real competitors. It correctly enforces uniqueness of rates without relying on uniqueness of the voltage matrices.
- `Counterexample` uses one grid and utility for both states, the correct order on counts, and a strict increase in at least one rate. This existential specialization is logically sufficient to refute the universal assertion. I found no mismatch in the formal statement. This check does not certify a compiled theorem, its axioms or an independent kernel replay.

## 5. Reproduction

Use Python 3.8 or newer with the standard library. From the directory containing [the independent checker](reproduce.py), run

```sh
python3 reproduce.py
```

The script solves the subtree equations from the leaf upward and derives the rates and multipliers using rational arithmetic. It verifies the linear identity on all seven coordinate basis vectors, which suffices by linearity for every real matrix tuple. It also checks the utility identity coefficient by coefficient as a polynomial in $\sqrt{q_j}$. The sign and equality arguments above explain why these identities bound every feasible competitor.

Both `python3 reproduce.py` and `python3 -O reproduce.py` passed with Python 3.13.5. The objective values were 5880 and 6456. The expected last line is

```text
PASS. Station 3 per-vehicle rate increases by 6640/20449
```
