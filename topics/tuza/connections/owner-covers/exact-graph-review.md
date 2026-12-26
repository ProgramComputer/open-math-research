# Review of the deterministic maximum-packing argument

26 December 2026 UTC. Independent agent-assisted open review. **Pass** for the deduction of [Theorem 1](exact-support.md) from [Lemma 2](exact-support.md#3-specification-of-the-example). The [probabilistic construction](exact-probability.md) is the subject of a separate review. No Lean or Rocq checks.

The result obstructs the strengthened bound even with exact maximum packing support. The [adaptive estimate](adaptive.md) requires triangle-free $K$ and the [parity estimate](parity.md) needs additional rank conditions to remove its extra charge. The examples have $\tau/\nu\to3/2$, so they satisfy Tuza's inequality for large parameters.

## Cover estimate

- The [clique partition](reservoir.md#4-an-economical-cover-induces-a-partition) uses the kept clique edges. Summing degrees outside a maximum-degree neighborhood bounds the number of missing cross edges by $2D$. The codegree bound therefore gives $\sum_v l_vj_v\le4a\lambda D$. Splitting at $\epsilon m$ costs at most $\epsilon q+4aD/(\epsilon t)$ opposite-side kept links. The second term is $o(q)$ for fixed $C,s$ because $a/t=s/h$. The imbalance costs at most $a^2/4$ after crediting $D$.
- Counts within $V$ use occurrences. Every listed block face already has a purchased occurrence, even if its underlying edge appears elsewhere. Adding all same-side kept base occurrences forces the [block table](reservoir.md#how-to-force-a-cut) separately in each block and counts the required auxiliary and matching occurrences. Hence $b_0+f\ge b$. Excess multiplicity in $b_0$ is bounded by the deletion count.
- Both clique parts qualify for the common-neighbor estimate. Each qualifying occurrence in $F_i$ contributes to $e(S_x)-e(T_x)$ at every common neighbor in $X_i$. The exceptions and the errors summed over $t$ local estimates cost $O(\epsilon kq)$. Dividing by $k/2$ uses $m/(nk)=1/a$. Splitting the link discrepancies by sign justifies the replacement by $\rho_i a$, and Cauchy–Schwarz gives the negative quadratic term in (4).
- Completing the square leaves $R^2/q-48R/C\ge-576q/C^2$. Deleting an edge lowers $\tau$ by at most one. Twice the block contribution $27P/4$ less $12P$ blue edges gives $3P/2$. The reverse bound follows by adding expected repairs of $3/4$ per block to $|B|/2$. The diagonal choice works since $a^2/q=q/t^2=s/h$ can also be made arbitrarily small. With $p\sim q/C$ the error $O(q/C^2)$ is $o(p)$.

## Packing and fractional certificate

After deletion the pairing triangles, auxiliary triangles and affine lines partition the blue edges. Each has total weight one. Every block face has two blue block edges and one red edge. These are the only contacts since no red edge has a common clique neighbor. Distinct blocks share no edge. Both kinds of mixed triangle use two links of total weight one, and every clique triangle has weight one. The fractional cover has total weight $|B|/3$, proving optimality.

**Further consequence.** Every maximum packing has this same support. Give both auxiliary edges of each auxiliary triangle weight $1/4$ by averaging the two allowed weight assignments. In any optimal fractional packing each positive-weight edge has load one, and any triangle of weight greater than one has packing value zero. These follow from equality in both steps of the weighted counting bound. Each auxiliary edge belongs to only one triangle in $V$, and every mixed triangle through it has weight $5/4$. Thus every auxiliary triangle has packing value one. It saturates its blue block edge and excludes all contacts through that edge. No red edge carries load. The total edge load is $|B|$, so every blue edge has load one, including the matching edges.

The [supplied checks](exact-checks.md) reproduced the [log](exact-check.log). I also checked all 16 auxiliary weight orientations and the averaged weights in a separate one-block example with mixed triangles through auxiliary edges.
