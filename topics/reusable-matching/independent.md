# Independent review of the sample-free weighted guarantee

**Verdict — pass.** The argument answers the weighted sampling question in [Bei, Tang and Wu, *Beating One Half for Online Bipartite Matching with Reusable Resources*, arXiv:2610.01993v1, §6, p. 23](https://arxiv.org/pdf/2610.01993v1#page=23) affirmatively under [their §2 model, pp. 5–6](https://arxiv.org/pdf/2610.01993v1#page=5). A single randomized online rule has a uniform competitive ratio strictly above $1/2$ against their nonanticipatory optimum. I found no mathematical gap or missing instance class. The improvement is extremely small. The argument leaves the optimal ratio and the possibility of matching the paper's numerical guarantee with no sampling open.

I independently read the primary source and the 28 Lean modules, compared the definitions with the question, and reconstructed the estimates below. I reviewed the statement and proof at source level. This report makes no independent build, exported-kernel or priority claim.

## Statement and probability model

`RmResolution.lean` states `Reuse.resolution` with the exact type `Reuse.SampleFree` defined in `RmQuestion.lean`. There are no premises on the theorem. The finite rank law and the positive improvement $\delta=1/(100K^2)$ are chosen before the resources, horizon and instance. Every finite set can be given a fixed order to break ties. The assertion holds for every such order. Arbitrary nonnegative real rewards, arbitrary compatible subsets, zero rewards, deterministic durations and empty instances are covered.

At fixed ranks the rule chooses an available compatible resource of highest price, breaking ties by the fixed order, or rejects if none exists. `Instance.run_online` compares instances with equal rewards and compatibility through the current slot. Their laws and future compatibility can differ. It requires agreement only on durations of actual earlier choices. The recursion uses the horizon cap solely in a busy test that is unchanged without the cap. The rank product law is private randomness independent of durations. The rule never queries a duration law or a fresh hypothetical use. The comparator can depend on the entire instance, including its laws. Its causality condition restricts only which realized durations it sees.

Here is my check of the indexing and the scope of `RawLaw`. Write $e=d-1$ for a positive duration $d$. A use at $s$ blocks exactly the later slots $t\le s+e$. Independently put one raw $e$ at each resource and time cell with its resource's law. Read that cell only after assigning it. For any fixed policy seed, each feasible observed history specifies values of the cells it has read. The next choice is determined by that history and the allowed instance data. Its new cell is independent of the history, with the correct resource law. Equivalently, the probability of any consistent finite transcript is the product of the masses of its observed durations. The same calculation uses successive draw numbers for each resource in the paper. Hence both conventions induce the same transcript and reward laws, including when a past duration exceeds the horizon. This comparison concerns each execution separately.

The ordinary product law on the finitely many countable cells satisfies every `RawLaw` field. In particular, an event invariant under changes to one cell is determined by the other cells, so intersecting with a specified capped value multiplies its probability by the prescribed mass. All events here are measurable on a countable space. Even for arbitrary capped input laws one can realize them by raw draws supported on $0,\ldots,n$. The assumptions are consistent and need only finite additivity and this freshness property. The above product-law interpretation and transcript comparison explain the encoding. The Lean files take the fresh-cell law as the probability model and do not separately construct an infinite stream or prove a change-of-index theorem about streams.

`Admissible` allows arbitrary dependence on past **raw** durations. A deterministic nonanticipatory benchmark induces such a plan by running its decisions with the observed cells, extending undefined histories by legal rejections if necessary. Conditioning on private randomness covers randomized benchmarks by averaging. In particular, bounding every deterministic plan bounds the optimum. Comparing expectations under one common law symbol imposes no coupling restriction. Each side uses its own marginal expectation.

## Occupancy and the residual scan

Let $z_{vt}$ be assignment probabilities and $p_v$ the law of $\min(e,n)$. At each $v,t$, the event of a new assignment and all the events of an earlier assignment still running are mutually disjoint. A choice at $s$ ignores the raw cell at $(v,s)$. Thus the load constraint is

$$
z_{vt}+\sum_{s\lt t} z_{vs}\Pr_{p_v}(e\ge t-s)\le 1.
$$

Nonnegativity, zero mass off compatible edges and $\sum_v z_{vt}\le 1$ follow directly. This is `RawLaw.raw_feasible`. The rank rule's payoff depends only on the capped table. Successive applications of freshness give the product mass of each capped table, as used in `RawLaw.project`. The benchmark's decisions need no such projection.

Fix ranks and condition on all duration rows except $v$. Every predecessor's decisions are then fixed. Indeed, induction in time shows that changing a resource's rank or duration row preserves every common predecessor's decisions. The resources ahead of a common predecessor still have the same order and the same histories. Thus the surviving slots are independent of the row being scanned. The conditional assignment probabilities $x$ for $v$ have load exactly one at every compatible surviving slot, since it either serves or is already occupied there.

For any row $y$, write $F_y(k)=\sum_{s\lt k} y_s$, with slots starting at zero. Splitting earlier starts into those still busy and those completed gives

$$
F_y(t+1)=\mathrm{load}_y(t)+\sum_e p_v(e)F_y(\max(0,t-e)).
$$

Restrict a feasible compatible comparison row $h$ to surviving slots. The restriction preserves feasibility by nonnegativity. At a positive entry its load is bounded by the scan's unit load, so the identity gives prefix domination by induction. At a zero entry the comparison prefix is unchanged. Averaging gives the exact `Profile.scan` inequality. Write $A_{vt}$ for assignment probabilities at fixed ranks and $S_{vt}=1-\sum_{w\prec v}A_{wt}$ for survival. Then $\sum_t h_t S_{vt}\le\sum_t A_{vt}$ for the original row. This works both for $h\le z_v$ and for $h\le\mathbb E A_v$, because rank averaging preserves load and compatibility. The proof of `Instance.profile_lp` supplies these properties from the dynamics.

## Rank law and the two charge estimates

Put $N=1{,}999{,}999$. The witness in `RmRanks.lean` has $N+2$ atoms. It gives masses $1/20$ at zero, $189/200$ at one, $1/(200\cdot2^j)$ at $2^j$ for $1\le j\lt N$, and $1/(100\cdot2^N)$ at $2^N$. The high atoms sum to $1/200$ with moment $(N+1)/200=10000$. For $x\gt 1$ up to the largest atom, the tail at the first qualifying $2^j$ is $1/(100\cdot2^j)$. Therefore $x\Pr(g\ge x)\le1$ for $x\ge0$, and it is at most $1/100$ for $x\gt 2$. Set $K=100+2^N$, $\varepsilon=K^{-2}$ and $G=\mathbb E g\ge10000$. The prices $q_v=c_v(1-\varepsilon g_v)$ lie between $c_v/2$ and $c_v$.

Use independent ranks $g_v$ and put $Z_v=\mathbf1_{g_v=0}$. Let $M=\sum z_{ut}c_u$ and $W=\mathbb E\sum A_{vt}c_v$. For a rank-dependent weight $b_v$ write $\mathrm{Pay}(b)=\mathbb E\sum_{v,t}A_{vt}b_v$ and

$$
\mathrm{Cap}(b)=\sum_{u,t}z_{ut}\mathbb E\sum_{v\prec u}A_{vt}b_v.
$$

For nonnegative weights $\mathrm{Cap}(b)\le\mathrm{Pay}(b)$ by slot capacity. Write $C=\mathrm{Cap}(c)$, $B=W-C$, $X=\mathrm{Pay}(cg)$, $Y=X+2KB$ and $L=\sum_{u,t}z_{ut}c_u\mathbb E(1-S_{ut})$. The scan gives $M-L\le W$.

Fix $u,t$ and the ranks other than $u$'s. An earlier $v$ with positive gap $w=c_u-q_v$ must have $w\le\varepsilon c_u g_u$. Moving $g_u$ to its maximum retains every such predecessor and its assignment mass by prefix stability, including ties. This gives one simultaneous vector of masses of sum at most one. For each gap the expected positive charge per unit of this mass is bounded by $w\Pr(g_u\ge w/(\varepsilon c_u))\le\varepsilon c_u$. When $c_u=0$ no positive charge is possible. Consequently $L-\mathrm{Cap}(q)\le\varepsilon M$. Applying the capacity bound to the nonnegative weights $q-2\varepsilon Kc$ gives

$$
\varepsilon Y\le W-L+\varepsilon M.
$$

Select a predecessor $v$ when both $q_v\lt c_u$ and $c_v(1-\varepsilon)\lt c_u$. Let $m_{utv}$ be its expected selected assignment mass, $m_{ut}=\sum_v m_{utv}$ and $P=\sum z_{ut}c_u m_{ut}$. Put $\ell_v=c_vZ_v$. The charge per unit of predecessor mass is

$$
c_u-c_v+\varepsilon(c_u-3c_u\mathbf1_{\mathrm{selected}}-\ell_v).
$$

For an unselected predecessor with zero rank, $c_u\le c_v$. With positive rank, $c_u\le c_v(1-\varepsilon)$. Both give nonpositive charge. For a selected predecessor, positive charge requires $w=c_u-c_v\gt 2\varepsilon c_u$, and the charge is at most $w\le\varepsilon c_u g_u$. The same maximum-rank argument uses the sharper tail, giving

$$
\varepsilon(L-3P-\mathrm{Cap}(\ell))\le C-L+\varepsilon M/100.
$$

Scanning with weights $c-\ell$ gives $0.95M-L\le W-\mathrm{Pay}(\ell)$. Using $C\le W$ and $\mathrm{Cap}(\ell)\le\mathrm{Pay}(\ell)$ yields $\varepsilon(0.94M-W-3P)\le W-L$.

## Weighted auxiliary comparison and conclusion

For fixed $u,t$ abbreviate $m=m_{ut}$ and $\sigma=Z_u S_{ut}$. Promoting $u$ to zero rank retains only predecessors priced at least $c_u$, all unchanged and disjoint from the previous selected mass. Averaging gives $\mathbb E\sigma\ge m/20$.

If $m_{utv}\gt 0$, then $v\ne u$, $c_v\ge c_u/2$ and $c_v(1-\varepsilon)\lt c_u$. At $g_u=0$ every positive rank of $v$ puts it strictly after $u$. Thus, conditional on the other ranks, $\sigma$ is constant as $g_v$ varies among positive values. This also holds when $g_u\gt 0$, since then $\sigma=0$. Hence

$$
\mathbb E[g_v\sigma]\ge G\mathbb E[(1-Z_v)\sigma]\ge G(m-1/20)/20.
$$

The last step uses $\sigma\le Z_u$ and $\mathbb E[Z_v Z_u]=1/400$. This avoids assuming independence between survival and the rank of $v$.

Let $R_{ut}$ be the reward mass in slot $t$ at or after $u$ for the fixed ranks. Then $c_v(S_{ut}-S_{vt})\le2R_{ut}$. If $v$ is later, each intervening winner starting with $u$ has reward at least $c_v/2$. Otherwise the left side is nonpositive. Multiplying by $Z_u g_v\le K$ and applying the moment estimate gives

$$
\frac{Gc_u}{40}(m-1/20)
\le \mathbb E[Z_u c_v g_v S_{vt}]+2K\mathbb E R_{ut}.
$$

Multiply by $m_{utv}$ and sum over $v$. Use $m\le1$ on the right and $m(m-1/20)\ge0.15m-0.01$ on the left, from $(m-0.1)^2\ge0$. After weighting by $z_{ut}$ and summing, the residual term costs at most $2KB$ by slot capacity. For the other term, at **each fixed rank vector** the auxiliary row for $v$ has entries

$$
h_{vt}=\sum_u z_{ut}Z_u m_{utv}\le\mathbb E A_{vt}.
$$

Indeed every $m_{utv}$ is at most this same expectation. The second scan comparison applies to this row, with multiplier $c_v g_v$ constant across slots. Averaging afterward bounds the term by $X$, giving

$$
\frac{G}{40}(0.15P-0.01M)\le Y.
$$

Finally, $W\lt (1/2+\varepsilon/100)M$ would give $W-L\lt \varepsilon M/50$ and $W\le0.51M$. The selection estimate forces $3P\gt 0.41M$, hence $0.15P-0.01M\gt M/200$. The auxiliary estimate gives $Y\gt 1.25M$, while the price estimate gives $Y\lt 1.02M$. This is impossible for $M\ge0$. No division by the comparator reward is needed.

The resulting ratio holds for all feasible occupancy vectors and therefore for the paper's benchmark. The auxiliary row, rank resampling and probability laws occur only in the analysis.

**Signed** — Independent agent-assisted reviewer, Codex (`independent_reusable`), 2026-12-15.
