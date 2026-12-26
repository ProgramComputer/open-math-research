# Independent review of the terminal demand bounds

Agent-assisted review for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693), 26 December 2026 UTC. The reviewer read the drafts without participating in their development. This is a nonblind review of two partial results. There is no Lean or Rocq verification or priority claim.

**Verdict.** Both bounds pass under the joint assumptions of an unrestricted endpoint obstruction, all steps in $[1,2]$, and an optimal endpoint history certificate with $d=0$. For demand only at $n=N-1$ the proof gives $1+s_n<1024$. For arbitrary demand it gives $(m-1)(S-M)\ge(S-3)/75$. This limits how late the demand can be on a long schedule. It leaves the unrestricted question open, even for this step range. The localized-support example should specify $R>0$ for its strict numerical comparison. I check the case $R=0$ separately below.

## Definitions and source

I checked the local source extract for Anonymous, *When averaging beats the last gradient iterate*, version 0.1.0-candidate, 20 December 2026, [§2, p. 4](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=4) and [§15, Conjecture 1, p. 19](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=19). The local PDF matched the checksum in the saved Zenodo record. This review addresses the objective-gap implication. The comparison is with the actual worst endpoint over all finite Euclidean dimensions. The external one- and two-step arguments are outside this review.

Take a convex differentiable function with gradient Lipschitz constant at most one and minimum zero at zero. Start with $\Vert x_0\Vert\le1$ and take $N\ge1$ steps $x_{i+1}=x_i-h_i g_i$ with $g_i=\nabla f(x_i)$. Put $s_i=\sum_{j<i}h_j$, $S=s_N$, $k=g_N$. Write $U$ for the worst $f(x_N)$. The source doubles this score and the benchmark. By the repository's [separation lemma](https://github.com/ProgramComputer/open-math-research/blob/377ea8ed922d0cae588c5256b6d6672111f3a78c/topics/gradient-averaging/summary.md), the obstruction relevant here is one maximizer with $U>1/(2+4S)$ and $k\cdot(x_i-x_N)\ge0$ for all $i<N$. These inequalities make the endpoint a minimizer on its iterate hull. The converse uses convexity of the unrestricted maximizing Gram face, which need not hold under a rank cap.

## Reconstructing the dual and contacts

With $y_i=x_i-g_i$, $u_i=f(x_i)-\Vert g_i\Vert^2/2$ and zero data at $\star$, write $I_{ij}=u_i-u_j-g_j\cdot(y_i-y_j)$. Smooth convex interpolation gives $I_{ij}\ge0$. I used the [output criterion](https://github.com/ProgramComputer/open-math-research/blob/377ea8ed922d0cae588c5256b6d6672111f3a78c/topics/gradient-averaging/dual/affine-output.md) and the [strict positivity lemma](https://github.com/ProgramComputer/open-math-research/blob/377ea8ed922d0cae588c5256b6d6672111f3a78c/topics/gradient-averaging/dual/variation.md) from PR 717.

Write $a$ for the envelope weight at $\star$. Then $d=1-a^2/(2U)=0$ fixes $m=1/a=1/\sqrt{2U}$. Write $T=m^2-m$. Scale the history flow by $m^2$ to give $F$, and append arcs into $N$ of weights $m$ from $\star$ and $m^2 b_i$ from the finite history. In the scaled full slack expression

$$
\Vert x_0\Vert^2-2m^2 f_N-2\sum_{i,j}F^{\mathrm{full}}_{ij}I_{ij}
$$

completing the square leaves the reduced form (7) and the square $\Vert m k-m x_N+m\sum_i b_i y_i\Vert^2$, with $T\beta_i=m^2b_i$. This follows by canceling $u_N$ using total terminal inflow $m^2$. The reduced form is nonnegative on arbitrary step data by the assumed certificate. At a maximizing trajectory of unit start the full expression is nonpositive, so both forms vanish and the slack is zero on every positive arc. This yields $y_N=\sum b_i y_i$ and $g_N\cdot y_N=u_N$. The strict positivity of $u_i$ at the obstruction excludes all return arcs and excludes $a=1$, which would force $y_N=0$. Thus $\beta_i=b_i/(1-a)$ is defined and has total mass one.

Setting $H_i=h_i$ in the $d=0$ condition $H_i=A_i$ gives

$$
F_{\star i}=m\left(h_i-b_i-h_i\sum_{j>i}b_j\right)
=h_i+\gamma_i,\qquad
\gamma_i=(m-1)\left(h_i\sum_{j\le i}\beta_j-\beta_i\right)\ge0.
$$

Each history site therefore has $u_i=g_i\cdot y_i$, and interpolation gives $g_j\cdot y_i\le u_i$ for **every** finite $j$, including $N$. Summing the sources gives $T=S+\sum\gamma_i=S+(m-1)(S-M)$ for $M=\sum_i\beta_i(1+s_i)$. Moreover $m^2<1+2S$ by the strict benchmark hypothesis. The terminal square gives $x_N=mk+\sum\gamma_i g_i$.

For $\beta_n=1$ set $D=1+s_n$, $t=h_n-1$ and $z=mt$. The source at $n$ becomes $1+z$, $T=D+z$, $x_n=(1+z)g_n+mk$ and $k\cdot y_n=u_n$ by the arc $n\to N$. These identities give (1) with precisely the stated scaling. The case $n=0$ already has $D=1$.

## Testing the form on signed data

The signed trials need only obey the steps. If the product $p_r=\prod_{i<r}(h_i-1)$ vanishes, the product estimate already holds. Otherwise $x_0=(-1)^j/p_j$ and $g_i=x_i$ up to the cut give $x_j=1$. Thereafter $y_l=1-(1+s_l-s_j)b$ for $j\le l<N$ and constant gradient $b$. Taking $u_i=g_i y_i$ makes only arcs $l\to i$ with $i<j\le l<N$ contribute a possible nonzero history slack. Its value is $(b-g_i)y_l$.

In the arbitrary-demand trial the suffix contributes $\sum_{l\ge j}\beta_l(1+s_l-s_j)=M-s_j+P_j$, where $P_j=\sum_{i<j}\beta_i(s_j-1-s_i)$. The constant and negative linear coefficients of $m x_N-(m-1)\sum\beta_i y_i$ are $H_j$ and $Z_j$ in the draft because $mS-(m-1)M=T$. At $j=N$, $P_N=S-M$, $H_N=m$ and $Z_N=0$. The polynomial is then constant. At $j\le n$ with single last demand the terms independent of reverse flow are

$$
p_j^{-2}-1-2s_j b+(D^2-s_j^2-z^2)b^2.
$$

For arbitrary demand put $q_j=\sum_{i<j}\beta_i$. In the notation of the draft the excess of $B_j^{(0)}$ over $s_j-mTq_j$ is $(m-1)(s_jq_j+H_jP_j)\ge0$. The term $C_j^{(0)}$ equals

$$
M^2-(M-T)^2-s_j^2+2mTP_j-2(m-1)s_jP_j-(m-1)^2P_j^2.
$$

Here $0\le P_j\le q_j s_j$ and $M\le S$, giving the stated upper bound. The $A_j^{(0)}$ estimate follows upon discarding $-(m-1)^2 q_j^2$.

For a reverse arc $l\to i$ crossing at least one cut through $r$, let $q=\min(l,r)$ and $d'=q-i$. Its contribution per unit flow to $\sum_{j=1}^r p_j A_j$ is $-2p_i$ if $d'$ is odd and zero otherwise. For $B$ the alternating part starts with a minus sign. Successive pairs cost $p_i h_j\le2p_i$ each, and an odd final term costs $p_i(1+s_l-s_q)$. The positive part gives at least $d'p_r$. This proves the mixed-term bound per arc, including $l\le r$, where the additional $s_l-s_q$ cost vanishes.

Write $p=p_r$ and $\delta=1-p^2$. The nonnegative constant terms give $J_j\le j\delta/(2p)$ for every $j\le r$. Each reverse arc through cut $j$ occurs in exactly one of $J_j,J_{j-1}$. Thus its cut mass bound is $(2j-1)\delta/(2p^2)$, whose sum is $r^2\delta/(2p^2)$. With $L=D$ or $L=S$ as appropriate, the $C$ estimate uses $j(L-s_j)\le L^2/[4(1+p)]$ since $s_j\ge(1+p)j$. In the general case $2(m-1)\sum p_jq_j\le r\delta/p$ controls the two additional terms using $m^2<1+2S\le 7S/3$ when $S\ge3$. In both cases the weighted polynomial is nonnegative for every real $b$, so $B^2\le AC$ also holds if $C=0$. The strict opposite inequalities under each product-failure hypothesis have the stated rational margins.

## Independent derivation of the budget bounds

Use $G_i=\Vert g_i\Vert^2$, $K=\Vert k\Vert^2$, $v=k\cdot x_N$ and $e_i=u_i-v$. The segment identity for $y_i$ gives $u_i\ge k\cdot y_i\ge v>0$ for $i<N$. Adding consecutive interpolation inequalities gives $h_i(g_i-g_{i+1})\cdot g_i\ge\Vert g_i-g_{i+1}\Vert^2$, which implies $G_{i+1}\le G_i$ for $h_i\le2$. Contact gives

$$
\Vert x_i\Vert^2-\Vert x_{i+1}\Vert^2
=h_i(2-h_i)G_i+2h_i u_i.
$$

There is a short way to recover both distance estimates. End the sum at $r=N$ or $r=n$ as in the corresponding draft. Write $x_r$ as a nonnegative combination of the gradients with total weight $c$, respectively $m+W$ or $1+z+m$. Let $\tau_i=s_r-s_i$ and use $L_i$ summed up to $r-1$. Then

$$
\Vert y_i\Vert^2+u_i=x_i\cdot y_i
=x_r\cdot y_i+\sum_{j=i}^{r-1} h_j g_j\cdot y_i
\le(c+\tau_i)u_i.
$$

Combining this with $\Vert x_i\Vert^2=\Vert y_i\Vert^2+2u_i+G_i=\Vert x_r\Vert^2+2\tau_i v+L_i$ gives

$$
G_i\ge\Vert x_r\Vert^2+\tau_i v+L_i-(c+1)u_i-\tau_i e_i.
$$

For general demand, write $W=T-S$. Then $k\cdot y_N\ge(1-a)v$ gives $0<K\le v/m$. Hence $\Vert x_N\Vert^2\ge mv$. The budget has the exact form

$$
L_0=2Wv-\Vert x_N-mk\Vert^2
$$

by $\Vert x_0\Vert^2=m^2(2v-K)$. This also rules out $W=0$. In that case $M=S$ requires all mass at $N-1$ and $h_{N-1}=1$. But $L_0\ge G_{N-1}>0$, since a zero gradient would leave $U=0$. Thus the localized-support example can safely take $R>0$.

For last demand, rescale to $G_n=1$. The suffix sign and gradient monotonicity give $0\le R=k\cdot g_n\le1$. Pairing $y_n=zg_n+mk$ with both supporting gradients gives $u_n=m(t+R)$ and $K=t+(1-t)R$. Thus $u_n-v=tR=w$, $\Vert x_n\Vert^2=1+(c+1)u_n$, and the common distance estimate becomes (5). Subtracting $\Vert x_n-(1+z)g_n\Vert^2$ from $\Vert x_n\Vert^2$ gives $1-z^2+2(1+z)u_n$. Substitution into (1) at equality yields $L_0=z^2-1+2s_nw$.

In both cases $1-p_r^2\le\sum_{i<r}h_i(2-h_i)$ follows by telescoping the product with preceding factors at most one. Summation by parts against the decreasing $G_i$ preserves prefix domination, including the final nonnegative boundary term. For $b_i=\eta(s_{i+1}^2-s_i^2)/L^2$ one has $b_i\le2\eta h_i/L$. With $\eta=1/12$ or $3/20$, the coefficient $(c+1+\tau_i)b_i$ is at most $2h_i$ in the stated ranges. Thus all $e_i$ costs can be absorbed. Integrating the decreasing remaining time against $2x dx$ gives the claimed lower sums.

For general demand $24W\ge S/3-W-1$ gives $75W\ge S-3$. For last demand use $2tR\le t/2+3R/2$ on the unit square and $m^2/(m-1/2)\le m+1$ for $m\ge1$. This gives $L_0/v\le3(m+1)/2$. At $D=1024$, the conservative bound $D-3-30(2+\sqrt D+1/64)$ equals $17/32>0$ and increases thereafter. This contradicts $L_0/v\ge(D-1)^3/(20D^2)$ throughout the excluded range.

## Exact checks

I ran the two supplied scripts with Python 3.13.5 and assertions enabled. Both passed, reporting 80 last-demand tests and 54 general-demand probes. They check algebra on constructed inputs. They do not create optimal trajectories or establish positive semidefiniteness.

The independent script [check_review.py](check_review.py) uses only the Python standard library. With Python 3.10 or later and assertions enabled, run

~~~sh
python3 -B check_review.py
~~~

Expected output is `PASS. 16662 reverse-arc checks and 132 full endpoint tests.` The first group tests each reverse arc at all eligible cuts on the five-step grid $\lbrace 1,3/2,15/8,2\rbrace^5$. The second builds flows via an intermediate site and appends the terminal arcs. It evaluates the original full slack expression with arbitrary lifted values and terminal gradients on four rational schedules, then compares it with the signed-trial polynomial plus the terminal square. The script also checks the constant margins. These are regression checks for the proof.

The reviewed draft SHA-256 digests identify the inputs before any editorial changes.

| File | SHA-256 |
| --- | --- |
| `last-mass.md` | `659caf9715e2ca06f8e6ef4a5bd33697e82500f6eea570adcd96158ee22dec24` |
| `general-mass.md` | `a7ea0f574f73e3e07c43bedf320d7af5a2f41367721129904e1b10752cdf3478` |
| `check.py` | `89fc55022207a15264ab5c4e5d45bb54a7a53ed138631ed2fbcce64452d40288` |
| `check_general.py` | `e29870bb762c9dd00a142b0d1e69ce2df06e858626b9438b49e4802d92659e9d` |
