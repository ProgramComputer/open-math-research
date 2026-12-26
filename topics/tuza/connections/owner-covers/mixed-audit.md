# Independent audit of the enlarged demand budget

26 December 2026 UTC. Agent-assisted mathematical and computational review for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). No Lean or Rocq verification. I reviewed [the conditional budget](mixed-budget.md), draft SHA-256 prefix `01c5565c1360`, [the integer checker](mixed-prices.py), prefix `731af6e31790`, and [the separate recount](mixed-recount.py), prefix `87cd6cd5288b`. The earlier supporting arguments are from research revision `7e08c589eadcd3f14be047437c6e5d3c8f5fdf1a`.

**Verdict.** The conditional budget passes, including the transfer of random requests to core owners with virtual connectors. The hypotheses in Section 1 of the budget imply the strict conclusion

$$
\tau(G)\le 2k+m-1
$$

whenever at least one type 3 exceptional owner is chosen. Here $k$ is the size of the maximum packing and $m$ counts all exceptional owners outside the chosen family. This conclusion uses the degree assumptions at competing slots. The arithmetic establishes no such assumptions. In particular this review does not address the separate equal-tip exchange or resolve the general conjecture.

## 1. Why the same random experiment works

I used the [packing setup](README.md#setup), [direct exchange](direct.md), [contact lemmas](virtual-structure.md) and [geometric review](virtual-review.md). Buy each one-mark owner's mark and its opposite spoke. Use the random cut on the **core** owners. All ordinary pairs involving a one-mark owner meet its mark. Localization puts any remaining interaction with a one-mark owner into the enlarged list of demands between core owners. All-core three-owner triangles have an uncut edge. The purchased mark and spoke also cover the one-mark owner and its pages. No random event at such an owner is needed, even if its spoke occurs among the core requests.

I checked the dependence assumptions of the [two-mark experiment](donor-geometry.md) in both directions.

* Distinct exterior pairs on a packed face give independent initial requests conditional on the face bits. The probabilities depend only on the roles. Each uniform occurrence has request probability $1/2$ and stable probability $1/4$. Other occurrences have both probabilities $1/4$. Fixed owners contribute no requests anywhere, including their $Q$ positions. They still contribute to structural counts and to the rank and split tests at their neighbors.
* At a uniform owner the distinct partner slots and the opposite-face exclusion leave two independent bits per neighbor after conditioning on the owner's bits and other initial request patterns on its face. A virtual connector affects neither of these two facts, as checked in the geometric review. For rank $u$ the uniform neighbors pass the two tests with probabilities $1-u/4$ and $3/4-u/4$. At a nonuniform neighbor three of four assignments pass the omission test and two pass the cancellation test. Integrating against $du/4$ gives $M_f(3/4)^l$ and $K_f2^{-l}$ with $f,l$ the respective neighbor counts. The rank tests forbid two omissions on one uniform pair. The stricter test for cancellation excludes a neighboring $Q$ omission.
* At a nonuniform owner $Z=bdz$ with neighbors $abx,azg$ the connector $ad$ may be virtual. At a $P$ split with both neighboring $H$ positions crossing, $b,z$ have one bit and $a,d$ the other. The independent bits at $x,g$ choose the two neighbors' $Q$ or $P$ splits. Hence each specified outcome has probability $1/32$. A $Q$ omission relying on the donor's $P$ split is covered by this adjustment, and a cancellation requires the uncut donor position itself. The reverse separation of donor Lemma 2 uses $ab,bv$ to forbid $av$ and uses no residual adjacency along $ad$. Thus conditioning on a late request leaves other initial requests on its face distributed as before. In particular its probability times the conditional probability of no stable request at the slot is $(1/32)(4S_i/3)=S_i/24$.
* In the joint selection lemma the overlap exclusions use owner edges, residual spokes, and localization. The ordinary pair obtained from reversed orientations uses a residual spoke as connector. This need for an ordinary pair remains satisfied in the enlarged setting. The two matchings of overlaps involve disjoint exterior signs. After conditioning on unit signs the common exterior sign contributes a term with nonnegative coefficient times a product of two face signs. Inclusion-exclusion for both primary slots active stably subtracts only the two constant marginal inactivity probabilities. Multiplying by the competitor inactivity polynomial and averaging preserves the lower bound from the constant contributions. Thus arbitrary repetitions are allowed. The proof needs neither independence between cancellations nor independence between distinct late requests.

## 2. Accounting and code comparison

Each nonuniform owner spends $7/4+1/32$ in expectation before charges to the units, leaving $7/64$ per donor occurrence. Its transfer to a uniform neighbor is $7/64-q_s$. A nonfixed uniform owner starts at two in expectation, with the omission saving one, while a cancellation trades one position for a separately bought spoke. After paying $q$ for its $Q$ slot, its $H$ allowance is therefore $B_s(f,l)$ of the [donor budget](donor-budget.md). A fixed owner costs two before the unit charge. Any incoming transfers to fixed owners can be discarded.

I independently compared the formulas to the two implementations. Write $F_i$ for initial inactivity and $S_i$ for stable inactivity. First condition on the set $J$ of prepaid slots. Its distribution factors because the three labels on one face are distinct. Given the set $A$ of initially active slots, the charge before cancellations and late purchases is

$$
\begin{cases}
\mathbf{1}_{|A|\ge2},&J=\varnothing,\\
|A|-1-\mathbf{1}_{A\cap J\ne\varnothing},&J\ne\varnothing.
\end{cases}
$$

The first formula also bounds ordinary-only faces in five-clique units by the [unit construction](checkpoint.md#the-cut-cover). Its mean is $1-\sum_{i<j}F_iF_j+2F_1F_2F_3$. The second has mean $1-\sum_iF_i+\prod_{i\in J}F_i$. Both cost at most one. Averaging gives the initial subtraction in the integer checker. The recount conditions on $J$ explicitly.

Only isolated cancellations are credited. The factor for initial inactivity of the other occurrences in the same slot is $2F_i$. With no prepayment, an isolated cancellation earns one when exactly one other slot was active. If that slot also has just one initial request from a $P$ split, halve the credit to prevent a double count. The chance of that latter pattern at slot $b$ is $g_bF_b/2$. This gives the subtraction $(g_b+g_c)F_bF_c/4$ inside the conditional coefficient. With prepayments, a cancellation outside $J$ saves one. Inside $J$ it receives half for another initially active prepaid slot and half for another stably active one. If every active prepaid slot disappears, the second half is unavailable and the first halves sum to at most the saving. These are the terms of $D_i$ in the donor budget. All are nonnegative in aggregate for each slot.

For a late request, a half discount in the case where $J$ is empty requires both other slots initially inactive. A qualifying prepaid slot earns the full rebate if alone in $J$ and at least one third otherwise, conditional on other prepaid slots initially inactive. This weaker rebate is valid since $|J|\le3$. The purchases preserve selected labels. Averaging gives the term $A_i$ of the donor budget. In particular even a cancellation saving and a late purchase on the same face are compared to successive stages of the same cover.

The joint selection calculation can first reduce each selection lower bound to $v_i=\min(x_i,2t)$ because all pair products are nonnegative and nondecreasing. Only then apply the square estimate to their sum. The resulting label contribution is $(1-\rho_s)(2tv_i-t^2-v_i^2/s)-\rho_s/s$. I checked that the recount divides the selection weight by $1-\rho_s$ only when that quantity is positive, and the integer checker uses the conditional weight directly. Each uses $t=11/100$ and the modified probabilities, including $\rho_3=5/32$.

## 3. Exhaustion and strict margins

The reduction to the degree cap follows by increasing $f$ at fixed $l$ in both integrals. The recount checks all smaller positive degrees too. The donor count enters linearly because $F_i,S_i$ depend on $n_i,g_i$ alone. A distinguished slot without a uniform occurrence needs at least one donor outside the separate fixed case. The integer checker uses the cheaper endpoint with that constraint. The recount visits all splits.

At $h\ge2$ decreasing size six to five or a size above seven to seven preserves the cap, transfer and prepayment probability, and weakly increases the debit. In the three-slot check the higher cap changes nothing if $g=0$ or $s\le3$. Otherwise only the other two slots can be sorted together. Both programs implement this distinction. The extra row may overlap the previous row at the level of actual graphs.

For the count cutoff, $0\le v_i\le2t$ gives a debit of at most $\rho_s/s+(1-\rho_s)t^2\le1/7$. Every slot's other contributions are nonnegative. Each uniform occurrence contributes at least $1/20$ before cancellation, and $q_s-S_i/24>1/20$ for $n_i\ge2$. Hence a slot with $n_i\ge29$ gives a strict margin of at least $29/20-3/7-1=3/140$. The other pruning tests omit only slots with lower bound strictly above $1+2/7$ or triples whose bounds sum strictly above one. Equality is retained in both enumerations. For a fixed single distinguished slot with $s\ge7$, the ordinary deficit $1-(3/4)^o-qo$ is largest at $o=5$ by its consecutive differences. The remaining margin after the label share is at least $2043/12800-1/7=1501/89600$.

| Face class | Reduced tests | Least margin |
| --- | ---: | ---: |
| No distinguished slots | 147 | $0$ |
| One | 8,192 | $5414323/1310720000$ |
| Two | 127,495 | $134689289/10485760000$ |
| Three with all lower caps | 546,259 | $11320151594957/687194767360000$ |
| Three with one designated higher cap | 932,886 | $107638434121/12884901888000$ |

Thus every face with a distinguished slot gives a strictly positive margin. This is strictness in the **sum** of the allocations, since the selection savings themselves are justified across all the slots of each label.

## 4. The extra edge

If any enlarged demand exists, at least one distinguished slot exists, giving positive total slack by Section 3. If there is a core owner with no enlarged demands, it costs $7/4$ before unit purchases and receives only two ordinary allowances. This leaves $1/4-2q=113/1000>0$ outside the units. These cases give expected cost strictly below $2k+m$. Some cover therefore has integer size at most $2k+m-1$.

The remaining nonempty case has only one-mark owners in the chosen family. Every such owner has its marked position bought and its opposite spoke paid. Localization ensures that no enlarged interaction is left. Choose one of these paid spokes, which is packed in a unit. In a four-clique cover the unit with that edge and its opposite. In a five-clique partition its vertices into a pair and a triple with the spoke endpoints in the pair, and buy the four edges inside the parts. Every triangle contains two vertices in one part. Both constructions fit two purchases per packed face, and the chosen spoke is already paid. Counting it once saves at least one. With $m$ unchosen exceptional owners paid at three each, this gives the same bound.

## 5. Reproduction

Use Python 3.10 or newer with the standard library and assertions enabled. I ran Python 3.13.5 from this folder. All four commands returned matching output.

```sh
python3 -B dg-review-local.py | diff -u dg-review-local.log -
python3 -B mixed-prices.py | diff -u mixed-prices.log -
python3 -B mixed-recount.py | diff -u mixed-recount.log -
python3 -B vreview-budget.py | diff -u vreview-budget.log -
```

The [earlier local checks](dg-review-local.py) returned 1,384 donor and neighbor purchase cases, 14,472 face cases preserving selected labels and 7,200 joint selection cases. The [integer result](mixed-prices.log) and [decimal recount](mixed-recount.log) agree on every row above. Variable denominators in the integer calculation are checked for zero remainder. The decimal calculation traps inexact operations.

My [independent rational check](vreview-budget.py) reproduces the [five counts and witness values](vreview-budget.log) by grouping the equal-role slots and counting possible third entries by binary search, with no individual slot pruning. It evaluates the reported minimizing faces by summing over all prepaid and initial active sets. It also checks the degree menus, the separate strict margins and all 3 and 10 minimum covers of a four- and five-clique, respectively. The two supplied full enumerations establish minimality over the reduced domains. The additional rational check verifies their domain sizes and witnesses.
