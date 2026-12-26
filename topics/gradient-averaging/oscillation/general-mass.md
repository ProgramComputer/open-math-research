# A bound on the mean location of an arbitrary terminal demand

Further partial theorem for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693), under the same assumptions as [the last-demand argument](last-mass.md) except that the history certificate with $d=0$ may have **any** normalized demand $\beta$. [Independent review](mass-review.md). No priority or formal verification claim.

Write $S=s_N=\sum_{i<N}h_i$, $a=\sqrt{2U}$, $m=1/a$, $T=m^2-m$ and $D_i=1+s_i$. All steps lie in $[1,2]$. Let $M=\sum_{i<N}\beta_i D_i$. Then every obstruction as above satisfies

$$
W:=m^2-m-S=(m-1)(S-M)\ge\frac{S-3}{75}.\tag{6}
$$

For example, for $R>0$ a certificate supported only on sites $i$ with $S-D_i\le R$ must satisfy $S-3\le75R(m-1)<75R\sqrt{1+2S}$. This bounds the length when $R$ is bounded. The case $R=0$ is impossible by the [review](mass-review.md). This note does not prove or disprove the unrestricted implication.

## Setup and shifted starting point

The source formula for a certificate with $d=0$ gives $S=(1-a)(M+m)$ on summing over the history. This is equivalent to the identity in (6). In particular $M\le S$, $W\ge0$ and $m^2<1+2S$ by $U>B$.

Use the reduced endpoint flow with terminal masses $a$ at the minimizer and $(1-a)\beta_i$ at history sites. Under the [terminal hypotheses](../dual/terminal.md) there are no return arcs. Scale the history flows by $m^2$ and write $F_{ij}$ for the scaled flows. The finite net demands are $T\beta_i$, and the sources at each finite $i$ are

$$
F_{\star i}=h_i+(m-1)\left(h_i\sum_{j\le i}\beta_j-\beta_i\right)>0.
$$

Consequently every history site is a contact. The quadratic form on arbitrary data satisfying the steps is

$$
Q=\Vert x_0\Vert ^2-\left\Vert m x_N-(m-1)\sum_i\beta_i y_i\right\Vert ^2
-2T\sum_i\beta_i u_i-2\sum_{i,j}F_{ij} I_{ij}\ge0.\tag{7}
$$

The $u_i$ cancel by flow balance.

## Product estimate

With $p_j=\prod_{i<j}(h_i-1)$ we prove, for $S\ge3$ and $1\le r\le N$,

$$
1-p_r^2\ge\frac1{12}\left(\frac{s_r}S\right)^2.\tag{8}
$$

Suppose otherwise and set $x=s_r/S$, $p=p_r$, $\delta=1-p^2$. Thus $p>19/20$. Use the oscillating prefix and constant suffix of [Section 1](last-mass.md) through each cut $1\le j\le r$. The prefix ends with $x_j=1$, and all gradients from $j$ through $N-1$ equal the free scalar $b$. If $j=N$ the suffix is empty and the resulting polynomial is constant. Write

$$
q_j=\sum_{i<j}\beta_i,\quad P_j=\sum_{i<j}\beta_i(s_j-D_i),\quad
H_j=1+(m-1)q_j,\quad Z_j=T-s_j-(m-1)P_j.
$$

Here $0\le P_j\le q_j s_j$. Direct substitution gives

$$
m x_N-(m-1)\sum_i\beta_i y_i=H_j-Z_j b,\qquad
\sum_i\beta_i u_i=(1-q_j)b-(M-s_j+P_j)b^2.
$$

Consequently the coefficients $A_j,-2B_j,C_j$ of the dual polynomial in the preceding note are unchanged in their reverse-flow contributions. The terms independent of reverse flow now have the following values or bounds.

$$
\begin{aligned}
A_j^{(0)}&=p_j^{-2}-H_j^2\le p_j^{-2}-1-2(m-1)q_j,\\
B_j^{(0)}&=T(1-q_j)-H_j Z_j\ge s_j-mTq_j,\\
C_j^{(0)}&=2T(M-s_j+P_j)-Z_j^2\le S^2-s_j^2+2mT S q_j.
\end{aligned}
$$

For the last line, use $2TM-T^2\le M^2\le S^2$, expand the square and drop $-2(m-1)s_jP_j-(m-1)^2P_j^2$.

Summing the first bound with weights $p_j$, the odd-parity argument in the preceding note gives

$$
2J_r+2(m-1)\sum_{j=1}^r p_jq_j\le r\delta/p.
$$

The same bound through each earlier cut gives the same estimates on $M_j$ (reverse-flow masses across a cut) as in that note. The alternating-pair proof now uses $1+s_l-s_j\le S-s_j$ and $s_l-s_r\le S-s_r$ since $l<N$.

Put $E=\delta/(2p^2(1+p))$ and let $A,B,C$ be the three weighted sums. Using $mT/(m-1)=m^2<1+2S\le 7S/3$, the additional costs from $q_j$ give

$$
\begin{aligned}
A&\le r\delta/p,\\
\frac{B}{r s_r}&\ge\frac{p(1+p)}4-(1-p)E-\frac{\delta(1-x)}{2p x}-\frac{7\delta}{6p x}>\frac13,\\
\frac{C}{rS^2}&\le1+E+\frac{7\delta}{3p}.
\end{aligned}
$$

For the middle bound use $x\le1$, $x(1-x)\le1/4$, $p>19/20$ and $\delta<x^2/12$. With those same constants, $AC/(r^2s_r^2)\le(1+E+7\delta/(3p))/(12p)<1/9$, contradicting $B^2\le AC$. This proves (8).

## Terminal budget

Resume the actual obstructing trajectory, with $K=\Vert k\Vert ^2$ and $v=k\cdot x_N>0$. The terminal contact gives $f_N=v-K/2$ at unit starting radius. The terminal equality in the envelope gives $y_N=(1-a)\sum_i\beta_i y_i$. In particular

$$
x_N=m k+\sum_{i<N}\gamma_i g_i,\qquad
\gamma_i=(m-1)\left(h_i\sum_{j\le i}\beta_j-\beta_i\right)\ge0,\qquad
\sum_i\gamma_i=W.
$$

The suffix conditions and $h_i\ge1$ give $k\cdot y_i\ge v$. Thus $v-K=k\cdot y_N\ge(1-a)v$, so $K\le v/m$. Also $e_i=u_i-v\ge0$ because $v_N=0$.

Write $G_i=\Vert g_i\Vert ^2$, $\tau_i=S-s_i$, $\rho_i=h_i(2-h_i)$ and

$$
L_i=\sum_{j=i}^{N-1}(\rho_j G_j+2h_j e_j).
$$

Contact gives $\Vert x_i\Vert ^2=\Vert x_N\Vert ^2+2\tau_i v+L_i$. Since $\Vert x_0\Vert ^2=m^2(2v-K)$, we have

$$
L_0=2(m+W)v-m^2 K-\Vert x_N\Vert ^2\le2W v.
$$

The inequality follows from $m^2 K+\Vert x_N\Vert ^2\ge2m v$. Also $\Vert x_N\Vert ^2\ge v^2/K\ge m v$.

Comparing distances to $y_i$ along the suffix as in the preceding note gives $G_i\ge\Vert x_N-y_i\Vert ^2+L_i-2\tau_i e_i$. The nonnegative expansion of $x_N$ and contacts imply $x_N\cdot y_i\le(m+W)u_i$. Substitute $\Vert y_i\Vert ^2=\Vert x_i\Vert ^2-2u_i-G_i$ to obtain

$$
\begin{aligned}
G_i&\ge\Vert x_N\Vert ^2+\tau_i v+L_i-(m+W+1)u_i-\tau_i e_i\\
&\ge(\tau_i-W-1)v-(m+W+1+\tau_i)e_i.
\end{aligned}
$$

For $S\ge3$ set $b_i=(s_{i+1}^2-s_i^2)/(12S^2)$. Equation (8) and summation by parts against the nonincreasing $G_i$ imply $\sum\rho_iG_i\ge\sum b_iG_i$. We have $m+W+1+\tau_i\le m^2+1\le2S+2$, so $b_i(m+W+1+\tau_i)\le 2h_i$. The nonnegative $e_i$ costs in $L_0$ cover all their negative terms. Integration as in the preceding note gives

$$
2Wv\ge L_0\ge v\sum_i b_i(\tau_i-W-1)\ge\frac v{12}\left(\frac S3-W-1\right).
$$

Rearranging proves (6). For $S<3$ it follows from $W\ge0$.

## Exact checks

Use Python 3.10 or later with assertions enabled. Run these commands in this directory.

~~~sh
python3 -B check.py
python3 -B check_general.py
~~~

The second command printed `PASS. General weights, constant bounds and 54 rational probes.` It checks the new rational margins, expands (7) on trial vectors with demand distributed among several sites and checks the terminal and distance identities. The script generates data for algebra checks without imposing optimality or feasibility. The first command checks the shared alternating sums and its output is documented in the companion note. The mathematical claims use the arguments on paper.
