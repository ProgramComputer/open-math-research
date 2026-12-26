# Independent mathematical review of the lossy peak reduction argument

**26 December 2026 · Agent-assisted review · Pass for the bounded, initially full model with capacity measured after conversion.** I checked the proposed argument underlying the [paper](paper.pdf) and the [Lean specification](lean/BQuestion.lean). I found no gap in the proof for either Table 3 rule. This review concerns the argument and statement. It was conducted before the final manuscript and does not certify its exposition, a Lean build or a kernel replay.

## Which question is answered?

I compared the [journal abstract and available excerpts](https://www.sciencedirect.com/science/article/pii/S2210537911000357) of Johnson, Bar-Noy, Liu and Feng, [*Energy peak shaving with local storage*](https://doi.org/10.1016/j.suscom.2011.05.001), with the indexed text of the [2 July 2011 preprint](https://citeseerx.ist.psu.edu/document?doi=9c2f0659f1fec5ff815c4e76bd849b3aa48b65e9&repid=rep1&type=pdf#page=19). I could not check the full journal text. Page and section numbers below refer to that preprint.

- Definitions 2.1–2.2 and Observation 2.1, p. 6, allow signed effective demand and assume its maximum $D$ is positive. Section 4, p. 11, compares peak **reductions**. Section 7, pp. 22–25, and the conclusion, pp. 29–30, identify the outstanding lossy guarantee.
- Table 3 and Definitions 6.1–6.2, p. 19, give the two bounded rules. Figure 4, p. 25, starts with a full battery and puts the efficiency on incoming surplus. The common constant efficiency $0<r\le1$ is a special case of the proposed slotwise efficiencies. Capacity may be zero. There is no required terminal level.
- The most recent full start includes the current start. This follows the lossy Definition 6.2 and the restart after overflow in the proof of Corollary 7.2, p. 24. Reading “prior” in the earlier lossless Definition 4.1 as strictly earlier would even leave the initial index undefined. The reset rule uses the remaining horizon including the current slot.
- Section 5, pp. 17–18, says to meet the target as closely as possible and raise the request on shortage. By Definition 2.2 that branch requires $d_i-T_i>b_i$. The printed less-than test conflicts with the prose. The charge line also repeats the lossless formula. Theorem 6.3, pp. 21–22, and Figure 4 support measuring capacity in usable stored units. With $B-b_i$ units of room, one can accept $(B-b_i)/r_i$ units of incoming energy. A separate limit on incoming energy can change the answer, as shown below.

## Proof checks

For any interval, net withdrawal at a common request $u$ is the sum of $F_j(d_j-u)$, where $F_j(v)=\max(v,r_jv)$. This agrees with upper area minus efficiency times lower area in Definition 6.1 for constant efficiency. The sum decreases continuously from positive to negative infinity and is nonpositive at $D$. Its unique solution at level $B$ is therefore at most $D$.

Fix an arbitrary endpoint and use the latest full start of the planned trajectory through that endpoint. The trajectory can be defined even if its level becomes negative, so selecting this block assumes no feasibility result. In the block, earlier updates cannot have clipped at capacity. If the first slot charges, the endpoint must be that slot and the block is safe. Otherwise its withdrawal weight is one, including ties. This argument also works with flooring because the floored trajectory determines its own full starts.

In block indices, let $x_i=D-d_i$, let $y_i$ be $D$ minus the block prefix average, and let $w_i$ select the actual slope for the planned withdrawal. The weight $w_j$ supplies a lower bound on $F_j(v)$ for **all** arguments through $F_j(v)\ge w_jv$. At the current index one can use $F_i(v)\ge v$ even on a charge. With $A_i=B+\sum_{j\le i}w_jx_j$ and $W_i=\sum_{j\le i}w_j$, these give $(1+W_{i-1})y_i\le A_{i-1}+x_i$. Keeping the first term separate yields

$$
\sum_{i=1}^m w_i y_i
\le B+w_1x_1+\sum_{i=2}^m w_i x_i + A_m\sum_{i=2}^m \frac{w_i}{1+W_{i-1}}
\le H_m A_m.
$$

The last sum starts with denominator 2. To check the interpolation step, write $S_k(a)=\sum_{j=0}^{k-1}1/(a+j)$. By convexity, $u/a+S_{k-1}(a+u)\le(1-u)S_{k-1}(a)+uS_k(a)$ for $0\le u\le1$. Induction gives the claimed bound. Each rule has a fixed denominator $H\ge H_m$ on the block and a planned reduction at most $y_i/H$. Rule 2.a includes this prefix among all its intervals. Rule 2.b uses this prefix directly. A zero floor can only decrease the planned reduction at a given state. Hence total withdrawal is at most $A_m-\sum_i w_ix_i=B$. Clipping at the endpoint preserves nonnegativity.

For any feasible comparator capped by $R$, monotonicity and summation bound the net withdrawal at $R$ on each interval by its starting charge minus its ending charge, hence by $B$. Every generalized average is therefore at most $R$. For $R\le D$, the target bound uses $H\le H_n$. For $R>D$, every target is at most $D$. With nonnegative requests the comparator has $R\ge0$, so flooring preserves the bound. Trimming a surplus leaves the clipped state unchanged, even when the raw trim would be negative and the excess free energy spills.

## Formal statement

`Shaving.HarmonicGuarantee` gives the two rules and both floor conventions. `Data.peak` forces a nonempty horizon. The half-open intervals and zero-based offset in `harmonic (p.n - s)` agree with the inclusive source. The first conjunct specifies existence and uniqueness despite the use of choice. The recursion retains underflow and resets on equality with capacity. The theorem requires feasible actual purchases and equality of their clipped update with the planned state. Comparator feasibility even allows disposal. The bound for each purchase against every feasible cap gives the peak inequality directly by taking a largest purchase and an optimal comparator. The multiplication form also handles zero savings. This states the full competitive inequality without a separate algorithm for computing the offline optimum.

## Reproducible checks and sensitivity to the charge limit

Run `python3 independent.py` in this directory with Python 3.10 or later and assertions enabled. [The checker](independent.py) uses exact fractions. It sweeps demand breakpoints for online averages. Independently, it propagates minimum required charge backwards for a trial offline cap. Each violated affine bound raises the cap to a necessary value. The first feasible cap is optimal and the script also checks it forwards.

The exhaustive part covers horizons 1–4, demands in $\lbrace -3,0,2\rbrace$ with positive maximum, efficiencies in $\lbrace 1/3,1\rbrace$ chosen independently by slot, and capacities $0,1/2,2,9$. Four special cases and 300 seeded cases supplement it. With Python 3.13.5 the result was

```text
PASS: 5160 instances, 20640 online runs
1172 reset histories changed with flooring, 1283 negative signed optima
```

The separate `check_input_limit` test illustrates why the charge interpretation matters. Suppose the **input** is limited to $B-b_i$ before multiplying by efficiency. Keep the shortage correction consistent with Definition 2.2. Set $B=1$, $r=1/100$ and demands $(101,0,101,0,101)$. At request 100 each peak contributes $1$ and each valley contributes $-1$. Thus every interval average is at most 100 and each prefix ending at a peak attains 100. Both rules plan to withdraw $z=1/H_5=60/137$ at each peak. All interval averages are at least $-1$, since every slot withdraws at least one at that request. Thus valley targets are at least $101-102/H_5>1$. Each valley multiplies empty space by $99/100$ and never restores a full start. The energy available at the last peak is

$$
1-z\left((99/100)^2+99/100\right)=9397/68500<z.
$$

After correction the online saving times $H_5$ is $9397/30000<1/3$. An offline schedule under the same input limit saves $1/3$ by spending a third of the initial charge at each peak and buying nothing in the valleys. This diagnostic concerns the additional input limit. The theorem and the Lean statement cover capacity on stored energy.
