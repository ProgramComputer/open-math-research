# Independent blind review of the small-volume batch scheduling argument

**Agent-assisted review, 28 December 2026.** I read the primary source before the anonymous argument and wrote [an independent reconstruction](independent.py) before reading the supplied checker. I had no information about the authors of the argument or earlier assessments.

**Verdict.** The 48-job example disproves the exact 1992 conjecture. The general argument also proves the claimed sharp supremum for every integer $k\ge2$ in the stated positive-data model. I found no mathematical gap in either result. The disproof stands independently of the general argument.

## Source check

I inspected the scanned pages of Gregory Dobson and Ramakrishnan S. Nambimadom, *The Batch Loading and Scheduling Problem*, University of Rochester working paper QM 92-03, September 1992.

- [Sections 1 and 2, pp. 1, 3 and 5–7](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=6643&itemId=4423#page=3) specify one machine and all jobs available at time zero. Each batch belongs to one family and takes its family's processing time. Constraint (1b) allows equality at capacity. The p. 6 objective sums individual costs times completion times. Any fixed normalization to a mean cancels in the ratio. Empty batches can go last.
- [Section 4.1, pp. 14–15](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=6643&itemId=4423#page=16) sorts jobs by nonincreasing weight per volume within each family and places each in the earliest batch with enough space. It then sequences all batches by weighted processing time. [Section 3, pp. 9 and 13](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=6643&itemId=4423#page=11) gives the direction as decreasing batch weight per unit time. Section 4.1 gives no further tie rule. The auxiliary heuristic in §6.2 is distinct.
- [Section 6, p. 23](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=6643&itemId=4423#page=25) uses a strict volume fraction. The [Appendix, pp. 30–32](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=6643&itemId=4423#page=32) includes equality and proposes $(k+4)/(k+1)$ for the worst greedy-to-optimal ratio at each integer $k\ge2$. Both new constructions satisfy the strict condition. They leave the Appendix's lower-bound examples intact.

## Reconstruction

I enumerated all $8!$ labelled orders for each family and compared neighboring densities by cross multiplication. Exactly $720$ orders survive per family. The tied jobs have identical data. All surviving orders give the same two sets of labels after first fit. The first batch has volume $6002$. Adding the last job would give $7002>7001$. Combining the seven larger jobs instead uses $7000$, leaving the job of volume $2$ alone. Every job satisfies $7v<7001$.

For scale $w$, greedy gives weights $6008w$ and $999w$. The comparison gives $7005w$ and $2w$. All durations are one, so the heaviest batch goes first and swapping ties leaves every position's total weight unchanged. I checked both partitions and summed individual completion costs. The values are $G=348156$ and $C=252444$. Since $8G-11C=8364>0$ and $O\le C$, the conjectured upper bound fails.

As a separate check, the comparison is optimal. The reconstruction examines all $256$ subsets of each family to bound the weight finished in one slot. It credits all of a family's weight for any allocation of at least two slots. A dynamic program maximizes the sum of these credits over allocations of at most $t$ slots. Allocating more than two to any family cannot improve this bound. Hence total weight minus the computed maximum lower-bounds unfinished weight at $t$. With unit durations and no idle time, summing for $t=0,\ldots,11$ lower-bounds every schedule's cost. Idle time can only increase cost. The bound is $252444$, attained by the comparison.

I ran both commands with Python 3.13.5 and its standard library.

    python3 independent.py
    python3 verify.py

Both passed. The independent calculation gives $G/O=29013/21037>11/8$. The supplied checker correctly uses only feasibility of the comparison.

## General upper bound

**Prefix comparison.** Write $a=(k-1)/k$ and $b=1/k$. For a family with $m$ comparison batches, split each job proportionally in volume and weight into disjoint fractions. Each of the $2m$ virtual batches has normalized volume at most $a$, since $b\le a$. If greedy opens batch $r+1$, each previous batch then has volume strictly greater than $a$. Together they contain a density prefix. Any selection of $r$ virtual batches has volume at most $ra$. Its selected volume outside the prefix is at most the unselected volume inside, and every inside density is at least every outside density. This proves weight dominance even across density ties. Taking $r=2m$ would require prefix volume greater than $2ma\ge m$, impossible. Thus each family's greedy list fits its virtual slots. Zero padding preserves slot durations because a family's duration is fixed. Summing the separate family inequalities proves dominance at every global prefix. The integral of unfinished weight cannot increase. Removing padding and sorting the real batches can only improve the schedule.

**Sequencing cost.** Pair $i,j$ contributes $p_i p_j\min(d_i,d_j)$ for optimal ordering, where $d_i=w_i/p_i$. This term occurs twice in the integral of $D(t)^2$, while the individual terms $S=\sum_i p_i w_i$ occur once. Splitting leaves $S$ unchanged. The squared norms of $D(t/a)$ and $D(t/b)$ are $a(2O-S)$ and $b(2O-S)$. After division by two, the increase in cost is exactly their inner product. Cauchy–Schwarz gives $G\le O+\sqrt{ab}(2O-S)$. Thus the proposed supremum is an upper bound, strict for each nonempty finite instance with positive data. This covers unequal family durations.

## Sharpness

I verified that $B\ge3$ places each job strictly below the cap, separates the three densities, and forces an overflow of one unit. At fixed $n$, the pair formula makes sorted costs continuous even at ties or zero limiting weights. The limiting costs are $H_n$ and $H_n+X_n$. The comparison is feasible at each finite $B$, so there is no need to exchange optimization with a limit.

For $s=\sqrt{a/b}$ and $m=\lfloor n/s\rfloor$, the region $j\le m$, $i\le sj$ contributes at least $bsH_m-b\sum_{j\le m}j^{-2}$. The disjoint region $j<i/s$, $i\le n$ contributes at least $(a/s)H_n-a\sum_{i\le n}i^{-2}$. The total rounding loss is at most $2(a+b)=2$. Also $H_n-H_m\le(n-m)/(m+1)<s$. For fixed $k$ both errors vanish after division by $H_n$ as $n$ grows. The coefficients add to $2\sqrt{ab}$. This proves the matching lower bound. The stated factorization checks out, giving equality with the conjectured ratio at $k=2$ and strict excess for every $k>2$.

## Readability

The argument is understandable independently of the code. It puts the finite example before the general argument and motivates the inverse-square weights through the dilation inequality. The creation order and final execution order remain distinct. The manuscript could explain the scales $6$ and $1$ by the near tie $6008$ versus $5994$, make explicit that each virtual fraction scales both weight and volume, and show the two rounding losses and bounded harmonic tail as above. Emphasize that $B$ tends to infinity first at fixed $n$. Give the sequencing identity a separate label. These are expository suggestions. No change to the claimed mathematics is needed.

**Scope.** This initial review covers the mathematical argument and Python checks. No Lean or Rocq coverage follows from these checks. The formal theorem and typeset manuscript were unavailable at this stage.

## Follow-up review of the second example and formal scope

After recording the initial verdict, I received a second example and two Lean source files. I generalized the independent checker to run the same reconstruction for both examples. The commands above still pass. I also ran `python3 k3.py`, which passes.

For $k=3$, the cap is $3001$. Every job satisfies $3v<3001$. The ten family scales are $16,8,8,4,4,4,2,2,2,1$. Of $24$ possible orders per family, both density orders yield identical sets of jobs in the batches. The greedy loads are $2002,1000$ and the weights are $2004w,999w$. The comparison loads are $3000,2$ and the weights are $3001w,2w$. I obtained $G=916344$ and $C=523542$, so $4G-7C=582>0$. The independent lower bound over $20$ slots again gives $O=C$. This second example independently refutes the conjecture at $k=3$.

**Formal scope.** I read `BatchClaim.lean` and `Resolution.lean` against the original definitions. The proposed theorem `Batching.resolution` has type `Batching.Claim`, the conjunction of `Violation 3 40` and `Violation 7 48`. Each conjunct requires an instance of the stated size, strict job size bounds, a feasible greedy plan, and an optimal plan witnessing the strict reverse inequality after clearing the proposed denominator.

- `small` checks the integer parameters, valid family labels, positive weights and volumes, and the strict fraction test. `legal` checks nonempty single-family batches at or below capacity. `feasible` also compares the sorted concatenation to the original identifier range, excluding omissions, duplicates and foreign jobs.
- `pack` enumerates one family at a time, orders jobs by exact density cross multiplication, then inserts each in the first batch that can accommodate it. `sequence` sorts the combined list by decreasing batch weight, as required for unit durations. `costFrom` counts completion times starting at one. The stable insertion sort selects an allowed tie order. The independent enumeration confirms tie independence on these data.
- `jobs` supplies the indicated scales and positions of the small and last large jobs. `together` makes the comparison plan. `viaComparison` uses the least attainable natural cost to obtain an optimal plan and transfers the strict inequality from the feasible comparison. The two finite proofs invoke kernel reduction on the concrete obligations.

**Verdict on coverage.** These definitions and theorem statements cover an end-to-end disproof of the universal conjecture. The strict integer unit-time instances lie within both volume conventions. The formal claim does not identify the comparison costs as optimal, prove tie independence for all orders, or establish the general sharp supremum. The latter is a separate mathematical result. This source comparison makes no independent claim about compilation, axiom reports or kernel replay.

## Review of the anonymous manuscript

I read *The sharp cost of greedy batch scheduling with small jobs* as a standalone proof. I built the anonymous TeX source with Tectonic using cached resources, rendered all six pages with Poppler at 100 dpi, and inspected them. The tables, formulas, theorem labels and references were legible. I found no typographical defect that changes an argument. My source comparison concerns the original September 1992 paper. I did not review priority, the rest of the bibliography, contributor data, or the destinations substituted during anonymization.

**Mathematical consistency.** Theorem 1, Proposition 2 and Lemmas 3–4 have the correct hypotheses and conclusions. The first-fit packing order and final sequencing agree with the original. I recomputed the totals and the grouped minima in §2 independently. For $k=3$ the five subtotals are $50949,101898,128943,93015,19017$, giving $393822$. For $k=7$ the two subtotals are $31968,63936$, giving $95904$. Adding the isolated-list costs reproduces the two greedy values. The transfer of a strict comparison to an optimum is in the correct direction. The §5 formal coverage matches the source files. The upper and lower proofs retain the scope and limiting order checked above.

**Exposition.** The opening explains why a small leftover batch can matter even when most capacity is used. The abstract gives the correct asymptotic scale. The proof outline connects the finite examples, the comparison by prefixes and the choice of inverse-square weights. The worked examples and their grouped arithmetic are sufficient to reproduce the disproof without code. Lemma 3 separates the fictitious split, the greedy creation order and the eventual processing order. Lemma 4 gives the threshold function a concrete meaning before using it. The lower-bound section motivates both near equality in Cauchy–Schwarz and the small self contribution. It displays the floor losses, bounds the harmonic tail and keeps the two limits separate. Section 5 collects the verification details. The main argument needs no additional diagram, notation table or computational result.

Two minor improvements would help. Explain the finite scales after the table. Since $A/999$ is slightly larger than $k-1$, using adjacent scale levels in ratio $k-1$ brings a postponed batch of the larger family close in weight to the first batch of the smaller one. At $k=7$ these weights are $5994$ and $6008$. Also clarify the change of $w_i$ from a family scale in §§2 and 4 to a batch weight in §3, for example by writing $W_i$ in §3.

**Final verdict.** The manuscript passes mathematical and readability review. The two suggestions concern exposition only. The end-to-end formal statement is appropriate for the disproof. The sharp factor remains a separate paper theorem.

## Coordinator response

Section 2 now explains the choice of scale levels and compares 5994 with 6008. Section 3 uses $W_i$ for batch weights. Two DOI links point to Crossref records because direct publisher redirects returned HTTP 403 and 503 in the link checks. The [verification record](verification.md) reports the separate builds and kernel checks.
