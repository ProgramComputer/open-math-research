# Blind review of the statement and proof scope

**Agent-assisted review, 14 December 2026.** I received the primary source, anonymized arguments, Lean sources, verification script and export summary. I compared them without consulting the research history or other reviews. I did not build Lean or replay the export.

**Verdict.** I find the mathematical arguments sound. They answer the uniformity question for the original prediction domain and show why the answer changes under unrestricted continuations. The domain qualification is essential. The Lean theorem covers the stated metric formulation, its projection variant and the explicit scalar obstruction. Several identifications with the source hypotheses are made on paper, as detailed below.

## What the question asks

In [Köhler, Müller and Allgöwer, extended version, arXiv:2005.12413v3, Appendix B, Remark 12, p. 22](https://arxiv.org/pdf/2005.12413v3#page=22), the question concerns the coefficient of the **squared noise** in [Theorem 3, p. 21](https://arxiv.org/pdf/2005.12413v3#page=21). For fixed system and observer data, can one choose a finite $G$ and a threshold so that every larger horizon $N$ admits some $C_N$ for which every run and every $K$ satisfy

$$
\sum_{t=0}^K\left(\sigma(x_t)+\Vert x_t-\hat x_t\Vert ^2\right)
\le C_N\left(\sigma(x_0)+\Vert x_0-\hat x_0\Vert ^2\right)+G\sum_{t=0}^K\Vert \eta_t\Vert ^2 ?
$$

The [setup on pp. 2–3](https://arxiv.org/pdf/2005.12413v3#page=2) gives $s$ and both regulator maps on $\mathbb W$, with $X=\mathbb R^{n_p}\times\mathbb W$. [Page 20](https://arxiv.org/pdf/2005.12413v3#page=20) places the estimate in $\mathbb R^n$ and starts (38) there. The hypotheses do not ensure that its signal component stays in $\mathbb W$. Even (35) compares two signals in $\mathbb W$. Lemma 2 presents the ambient bound (39) as a conclusion. Theorem 3 does not list it as an assumption. Off-domain evaluation requires a choice of continuation or a change of the solve.

## Positive result

I checked `Gain.InDomain` and `Gain.Tracking` against the following source conditions.

| Source | Formal interpretation and check |
| --- | --- |
| (1), Assumptions 1 and 13 | `Plant.step` uses the plant and invariant signal maps. Inputs range over a common nonempty compact space. `reg` and `track` give (2). Feasibility alone suffices in place of strict interiority. |
| (4), (7), (38) | `Plant.loss` uses the two squared weighted distances. `residual` uses the squared plant distance to the regulator. `cost` recursively sums exactly the requested number of stages. Every finite plan extends to a sequence and the unused tail has no effect. `minimizes` compares against all plans and the true system applies the first action. `bellman` proves attainment and the required identities. |
| Assumptions 2 and 14 | With identity input feedback and global radius, (3) gives `sl`, `su` and `inc` on the entire prediction domain. Testing the regulator input yields the horizon-independent value bound in `Plant.estimate`. |
| Assumption 5, [p. 5](https://arxiv.org/pdf/2005.12413v3#page=5) | `lowO`, `highO` and `detect` use (12) at a common signal. With weighted metrics, divide the input and output constants by the respective smallest eigenvalues of $R$ and $Q$. Comparing with the regulator and dividing by the sum of these rescaled constants gives `Plant.storage`. |
| Assumptions 15 and 17 | The one-step bound `exoLip` follows by squaring the bound with factor $c_{u,w}/c_{l,w}$ from (35). The remaining squared Lipschitz bounds admit a common positive upper bound, increasing constants for the weighted metrics as needed. Continuity of the prediction and cost maps suffices for attainment. The proof needs neither the extra square-root regularity nor (39). |
| Assumption 16 | Substitute the noise norm for the real scalar and the value of the observer storage along the given trajectory for $O_t$. Each run of (36) satisfying (37) gives the required comparisons and decay. The constants precede the runs, while the storage sequence may depend on the run. Dropping (37c) and the update equation from the positive hypotheses enlarges the class covered. |

`Model.copy` compares two different horizons by copying a fixed number of controls. Contraction applies to the old trajectory with the horizon decreasing. Only the coefficient multiplying the state discrepancy grows with the copied length. That length is fixed before either horizon is chosen. `Model.drift` leaves enough stages for the comparison after the first action. The observer estimate and `accumulate` absorb the remaining error and sum through $K$ inclusively. I found no assumed gain or uniform value-continuity bound in the plant interface.

The constants precede the horizon sequence, noise, plans and initial states. Setting $n(t)=N-1$ recovers the constant-horizon question with even the initial coefficient uniform. The identity embedding in `original_domain` uses the raw estimate at every solve and requires it in $X$. For ambient estimates, `tracking` allows every nearest point and controls the raw squared error. The factor four follows from the triangle inequality. This second controller changes the initial signal supplied to (38).

## Ambient obstruction

I independently checked the scalar specialization. The true signal and the clipped reference coincide on $[-1,0]$, the regulator input is strictly interior and both regulator equations hold there. The continuous squared plant gap gives (3) and (12), absolute signal distance gives (35), and the explicit Lipschitz bounds cover Assumption 17. For errors $a=p-\hat p$ and $b=w-\hat w$, (36) gives the successor errors $a/2$ and $(|w|-|\hat w|)/2+3(a+\eta)/2$. Thus $36a^2+b^2$ has decay factor $1/2$ and noise coefficient $9$. The squared correction is bounded by $27/4$ times the storage plus $27\eta^2/4$. This verifies (37) even outside the signal set.

For $n=N-1\gt 0$, the impulse $-2/n$ takes the estimated signal to $3/n$ after the forced zero action. Increasing the next plan's first control by $b=1-u_0$ costs at most $2b$ immediately. The common tail starts with signal $6/n$ and plant gap $b$. The cost-difference induction bounds the tail change by $b(8-12)=-4b$. Therefore every minimizer saturates. The true residual at time two is one, the initial term vanishes and the noise energy is $4/n^2$. This forces $G\ge n^2/4$ even with arbitrary $C_N$. The obstruction leaves open the existence of a separate gain for each fixed horizon.

`Example.ClosedLoop` includes both recursions and optimization at the unprojected estimate. `Example.runs` proves infinite runs exist, and `Example.lower` applies to every run with the specified initialization and impulse. `Example.Uniform` places $G$ before $N$ and $C$ after $N$. I find no tie-breaking or vacuity issue. This continuation violates ambient (39) and ambient regulation, neither of which follows outside $\mathbb W$ from the stated hypotheses.

## Extent of the formal check

The separately defined `Gain.Remark12` in `GainQuestion.lean` is the conjunction of the two positive claims and `Example.Obstruction`. Its definition imports the statement and data modules without importing the proofs. `Gain.resolution` supplies all three components. I found no project axiom, omitted proof or circular assumption in the supplied sources. The export summary reports this type, 15,234 reachable declarations out of 15,234, and only `propext`, `Classical.choice` and `Quot.sound`. The raw export and checker logs were outside this review.

On inspection of the sources, the formal scope is complete for those three explicit propositions. The packet does not give a separate Lean implication starting with all named Euclidean hypotheses of Theorem 3. The weighted-norm conversion, extraction of the one-step bound from (35), and substitution of the observer storage are explained mathematically. In the scalar case `ValidData` checks the specialized identities and inequalities. Continuity of the displayed incremental Lyapunov functions, the identity feedback and the identification of the square root with absolute distance are elementary source correspondences outside that predicate. I would describe these distinctions explicitly in any verification claim.
