# Independent reconstruction of the two-node DECO-II/KT example

Agent-assisted mathematical review, 14 December 2026. This reviewer saw the candidate sources. A separate reviewer handles blind review.

**Verdict.** The proposed counterexample rules out uniformly sublinear worst-case network regret for every bounded prescribed gossip schedule on the same admissible matrix, even for a schedule selected after seeing that matrix. I found no gap in the finite bound or the communication consequences for prescribed schedules. The construction needs two coordinates and concerns the KT instance of DECO-II. It leaves the corresponding scalar question open.

## Source and conventions

Ortega and Jafarkhani ask the constant-gossip question in [§VII, pp. 12–13 of v1](https://arxiv.org/pdf/2510.15644v1#page=12) of [*Decentralized Parameter-Free Online Learning*](https://doi.org/10.48550/arXiv.2510.15644). I checked [Eq. (2), p. 1](https://arxiv.org/pdf/2510.15644v1#page=1), [Algorithm 1(ii), lines 7–14, p. 3](https://arxiv.org/pdf/2510.15644v1#page=3), [Definitions 3–4 and footnote 3, p. 4](https://arxiv.org/pdf/2510.15644v1#page=4), and [Theorem 4, Eqs. (65) and (67), p. 8](https://arxiv.org/pdf/2510.15644v1#page=8). The authors' [revision](https://github.com/TomasOrtega/DECO/blob/a49283923d11af5d0ae377f7584ec940b52c649e/tex/main.tex#L371-L428) makes the radial extension explicit. It states the network bound [for every comparator](https://github.com/TomasOrtega/DECO/blob/a49283923d11af5d0ae377f7584ec940b52c649e/tex/main.tex#L684-L696) and [retains the question](https://github.com/TomasOrtega/DECO/blob/a49283923d11af5d0ae377f7584ec940b52c649e/tex/main.tex#L847-L855).

With unit endowment the play from state $G$ at round $t$ is $G F_{t-1}(\lVert G\rVert)/t$. Each node **subtracts** its own loss subgradient before gossip. The matrix with diagonal $3/4$ and off-diagonal $1/4$ is symmetric, positive and doubly stochastic. Its eigenvalues on the mean and difference spaces are $1$ and $1/2$. Thus $q(t)$ repetitions preserve the mean and scale the difference by $2^{-q(t)}$. Network loss averages over both nodes' losses at both predictions. Averaging only the two local evaluations would omit the decisive term.

## All lengths and all prescribed counts

Fix $n,B\ge0$ integers. Write $M=n+2$, $H_j=F_j(j)$, $r=2^{-B}$, $d=r/(32M^2)$, $e=d^2$ and $A=(M-1)H_{M-1}/M$. At node $\sigma=\pm1$, the four successive losses are $-x$ for $n$ rounds, $-(1-e)x-\sigma d y$ for one, $\max(-x,-A-\sigma y)$ for one, and $x$ for $M$ rounds. The split has squared gradient norm $1-e+e^2\le1$. The maximum of the two unit-slope affine functions is convex and 1-Lipschitz. All losses vanish at zero. None depend on the realized counts.

I obtained the estimates directly from the Gamma formula. For $m,k\ge0$, $j=m+k$ and $0\le s\le 1/2$, recurrence and reflection give

$$
F_j(m-k-s)=
\frac{\prod_{i=0}^{m-1}(2i+1-s)\prod_{h=0}^{k-1}(2h+1+s)}
{j!\cos(\pi s/2)}.
$$

The ratio to the value at $s=0$ is at least $(1-s)^m\ge1-ms$. On nonnegative inputs below $j+1$ the potential is nondecreasing since its logarithm is even and convex. At $s=0$ the formula gives $H_M=2^{-M}\binom{2M}{M}\ge2^M/(2M+1)$ and $F_{2M}(0)=4^{-M}\binom{2M}{M}\le1$.

Through round $M-1$ the horizontal prediction is $H_t-H_{t-1}$, since $H_t/H_{t-1}=(2t-1)/t$. Total cost there is $1-H_{M-1}+e(H_{M-1}-H_{M-2})$. Set $a=2^{-q(M-1)}$. After the split the states are $(M-1-e,\sigma ad)$. Their norm $D$ lies between $M-1-e$ and $M-1$ since $a^2 e\le e$ and $M\ge2$. The predictions $(X,\sigma Y)$ then satisfy

$$
0\lt X\lt A,\qquad
Y=\frac{ad}{M}F_{M-1}(D)\ge\frac{ad}{4M}H_M.
$$

Here $(M-1)e\le1/2$ and $H_M\le2H_{M-1}$. Each own loss has unique active branch $-x$. Each cross evaluation is at least $-A+Y$. Since $A=H_M-H_{M-1}$, cumulative cost through round $M$ is at least $1-H_M+Y/2$.

Before reversal step $k+1$, for $0\le k\lt M$, the horizontal state is $M-k-e$ and the vertical magnitude is at most $d$, independent of subsequent counts. Set $P_k=F_{M+k}(M-k)$. The product formula gives $P_k-P_{k+1}=(M-k)P_k/(M+k+1)$. Monotonicity and the shift bound with $m=M,s=e$ give cost at least $(1-e)(1-Me)(P_k-P_{k+1})$ because $M-k\ge1$. Summing and using $P_M\le1$ yields

$$
R^{\mathrm{net}}_{2M}(0)
\ge H_M\left(\frac{ad}{8M}-(M+1)d^2\right)
\ge \frac{H_M r^2}{1024M^3}\left(3-\frac1M\right)
$$

when $q(n+1)\le B$. This is stronger than the claimed finite inequality. The sole use of the cap is $a\ge r$.

The origin is a valid fixed comparator. At horizon $2M$ the aggregate slope near zero is $(e,0)$, so the origin is not yet a minimizer. The manuscript's optional extra common loss $-ex$ cancels that slope. Its payment is nonnegative since the horizontal state after round $2M$ is $-e$. Convexity makes zero a hindsight minimizer at $2M+1$.

Use $B=q(t)$ and $M=t+1$ for a prescribed schedule. An eventual upper bound $R^{\mathrm{net}}_{2M}(0)\le2M$ uniform over losses gives $2^{M-2q(t)}\le2048M^4(2M+1)$. Thus $q(t)\ge t/2-(5/2)\log_2 t-O(1)$ and the cumulative count has lower limit at least $1/4$ after division by $T^2$. Different horizons use different losses, as allowed for worst-case regret. A common hard cap also gives the finite bound pathwise for adaptive counts, by uniqueness of the local gradients. The cumulative conclusion uses the same prescribed schedule across inputs.

## Formal scope and reproduction

I compared the source of `Split.resolution` and `Split.CommunicationQuestion` with the protocol. `KtNetwork` uses explicit Euclidean coordinates, the four-term average and a zero comparator. Lean index $i$ means round $i+1$. `KtPotential` fixes unit endowment. `FiniteBound` chooses legal losses and feedback before quantifying over schedules. The stronger $H_M$ bound is supplied by `fixed_stream` instantiated with `kt_rules`. The principal theorem includes the impossibility and the weaker explicit conclusions $n\lt 8q(n+1)$ and $T^2\le64\sum_{t=1}^Tq(t)$ eventually. The sharper logarithmic rate, unique-gradient observation, extra comparator round and adaptive interpretation above are mathematical checks outside that theorem. This review did not rebuild Lean or replay the kernel export.

Run `python3 check.py` in this directory. I used Python 3.13.5, standard library only. [The script](check.py) powers the integer numerator of the matrix, infers feedback from the active local affine piece, and evaluates all four costs and the comparator. It encloses the Gamma product above using rational bounds from integer square roots, Machin's identity and alternating series for arctangent and cosine. The product also holds for $|s|\lt 1$, including negative shifts. All comparisons use integers or exact fractions.

Seven capped cases passed, including $n=B=0$, with one additional uncapped control. For $n=62,B=6,T=128$ the same losses gave the following outward-rounded intervals. The exchange totals include the last round.

| Schedule | Exchanges | Network regret at zero |
|---|---:|---:|
| $q(t)=1$ | 128 | [304648501.341, 304648501.342] |
| $q(t)=\lceil\log_2(t+1)\rceil$ | 777 | [9483623.614, 9483623.615] |
| $q(63)=6$, otherwise 20 | 2546 | [9483623.614, 9483623.615] |
| $q(t)=4t$, uncapped control | 33024 | [−23777.842, −23777.841] |

The finite tests check indexing and arithmetic on synthetic losses. The general lower bound follows from the inequalities above.
