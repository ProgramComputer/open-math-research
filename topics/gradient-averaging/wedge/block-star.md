# An obstruction for trajectories supported on faces through the last gradient

Partial result for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693). [Independent review](review.md). No novelty or formal verification claim. I use the optimality identities of [the variation note](../dual/variation.md) and [the strict terminal contact](../dual/terminal.md). Work in unrestricted finite dimension with any positive steps. Write $k=g_N$, $U=W(e_N)$ and $B=1/(2+4\sum h_j)$.

Suppose $U>B$ and an endpoint maximizer has $k\cdot(x_i-x_N)\ge0$ for every $i<N$. Then $u_i>0$ throughout, $v_N=0$, no dual flow returns to the minimizer, and the gradients have rank at least two with zero in their affine hull. Choose any optimal dual with no outflow from $N$. Partition the finite sites into consecutive constant-gradient runs. All visits of the last run have gradient $k$.

**Claim.** Some positive dual arc between different runs ends in a run other than the last one.

Equivalently, direct flow from each earlier run to the last run, with arbitrary internal flow and arbitrary injections from the minimizer, can never certify such a maximizer. The proof applies also to any coarser constant-gradient partition into consecutive blocks, meaning one may use the argument with a run split into multiple blocks if the hypothesized support condition holds for those blocks.

## Collapsing a run

Assume otherwise. Index the runs before the terminal run by $0\le i<m$. There must be at least one such run since the gradient rank is at least two. Write $A_i$ for its gradient, $X_i$ for its first point, $H_i$ for the sum of its steps, including the step to the next run. Thus $X_{i+1}=X_i-H_i A_i$. Put $\delta_i=A_i-k$. Let $T$ be the sum of steps in the last run so $x_N=X_m-Tk$.

By balance and connectedness, the mass $\psi_i$ entering run $i$ from the minimizer equals the total mass going from that run to the terminal run, and is strictly positive. Within run $i$, the lifted sites are $X_i-(1+s)A_i$, where $s$ is the sum of steps from its start to the site. Average these lifted sites with weights proportional to their outgoing mass to the terminal run, and write the average as

$$
Y_i=X_i-R_i A_i,\qquad 1\le R_i<1+H_i.
$$

Equal gradients imply equal $v$ by the two interpolation inequalities. The injection from the minimizer therefore gives $v=0$ throughout run $i$, and this also holds on the terminal run by $v_N=0$. For each outgoing site, tightness gives $k\cdot y=u=A_i\cdot y>0$. Consequently

$$
\delta_i\cdot Y_i=0,\qquad k\cdot Y_i>0,\qquad
\delta_j\cdot Y_i\le0\quad (j<m). \tag{1}
$$

The last inequality uses interpolation from the outgoing sites to all other sites.

## A sequence of positive pivots

Restrict the dual quadratic form to trial vectors with one gradient per run. The restriction is positive semidefinite and vanishes on the actual trajectory. The balance equations give it the expression

$$
U\Vert X_0\Vert ^2-\tfrac12\Vert k\Vert ^2-k\cdot y_N
-\sum_{i<m}\psi_i\delta_i\cdot Y_i. \tag{2}
$$

Indeed the finite arc sum in the dual form telescopes to $-k\cdot y_N+\sum_{l,j}\lambda_{lj}(g_j-g_l)\cdot y_l$, and arcs internal to one run drop out. Use independent variables $X_0,\delta_0,\ldots,\delta_{m-1},k$. Put

$$
w_i=k+\sum_{j\ge i}\psi_j\delta_j,\qquad q_0=1/(2U),\qquad \rho_0=0.
$$

The $X_0$ derivative gives $X_0=q_0 w_0$. We eliminate the variables in order $X_0,\delta_0,\ldots$. After eliminating through $\delta_{i-1}$ we maintain $X_i=q_i w_i+\rho_i k$ at the minimizing earlier variables. Set $D_i=R_i-\rho_i$, $a_i=2R_i-q_i\psi_i$. Differentiating (2) in $\delta_i$ at the minimizing earlier variables gives

$$
\psi_i(2R_i\delta_i+R_i k-X_i)+H_i w_{i+1}
=\psi_i a_i\delta_i+(H_i-q_i\psi_i)w_{i+1}+\psi_i D_i k. \tag{3}
$$

This holds on all remaining trial variables because the eliminated derivatives vanish. In particular $a_i\ge0$ by positive semidefiniteness. At the actual trajectory (3) vanishes. Since $Y_i=R_i\delta_i+(H_i/\psi_i)w_{i+1}$ there, taking the inner product with $Y_i$ and using (1) gives

$$
(q_i\psi_i-H_i)\Vert Y_i\Vert ^2/H_i =D_i k\cdot Y_i. \tag{4}
$$

Inductively $D_i>0$, starting with $D_0=R_0$. Thus $q_i\psi_i>H_i$. If $i<m-1$ then $a_i>0$ because a zero diagonal in a positive semidefinite form forces a zero row, whereas the coupling in (3) to $\delta_{i+1}$ is $(H_i-q_i\psi_i)\psi_{i+1}\ne0$. Solving (3) and substituting into $X_{i+1}=X_i-H_i(\delta_i+k)$ gives

$$
q_{i+1}=q_i+\frac{(q_i\psi_i-H_i)^2}{\psi_i a_i},\qquad
D_{i+1}= R_{i+1}-R_i+H_i+\frac{2R_i-H_i}{a_i}D_i>0.
$$

The first three terms in the second expression have positive sum by the range of the $R$'s. The remaining term is positive since $2R_i\ge q_i\psi_i>H_i$. This proves the induction. The final pivot does not need to be positive.

## Why a wedge cannot work

Project onto $k^\perp$ with projection $P$. If $P\delta_{m-1}=0$, (3) backwards forces $P\delta_i=0$ throughout, contrary to the rank bound. Otherwise let $e$ be the unit vector along $P\delta_{m-1}$. For $i<m-1$ we have

$$
P\delta_i=\frac{q_i\psi_i-H_i}{\psi_i a_i}Pw_{i+1}.
$$

Thus each $P\delta_i$ is a strictly positive multiple of $e$, by backwards induction. Each $PY_i$ is also a strictly positive multiple of $e$ by the formula preceding (4). Write $\delta_i=b_i(e-r_i k)$ with $b_i>0$. By (1) we have $r_i=e\cdot Y_i/(k\cdot Y_i)$ and $r_j\ge r_i$ for every $j$. All $r_i$ therefore coincide. Every gradient has the same strictly positive product with $Y_0$, contradicting the affine-hull condition. This proves the claim.
