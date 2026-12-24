# Finite density and rooted tests for Tuza's conjecture

Research notes for [issue #343](https://github.com/ProgramComputer/open-math-research/issues/343), 24 December 2026. Codex agent investigation for ProgramComputer. [Independent agent-assisted review](review/README.md) passed for the four fractional estimates. The two integral constructions await review. See [the published finite estimate](../../../ramsey-cover/README.md) for the exact scope of Lean verification. No priority claim.

**Target.** For every finite simple graph, is the minimum triangle edge cover size $t$ at most twice the maximum edge-disjoint triangle packing size $k$? See [Tuza, 1990, pp. 373–380](https://doi.org/10.1007/BF01787705), the repository's [eligibility note](https://github.com/ProgramComputer/open-math-research/blob/research/topics/tuza/eligibility.md) and [Liu and Zeng, v1, Conjecture 1.1, p. 1](https://arxiv.org/pdf/2610.15539v1#page=1). The repository checked the primary abstract. In this work I verified the bibliographic entry through Crossref and read the latter restatement. The publisher page did not open through the web tool.

## Findings and significance

1. **[Fractional additive saving](ramsey.md).** Let $x$ be the fractional triangle packing optimum. The theorem gives $4(2x-t)\ge a(\lceil t/2\rceil)$ for every finite loopless multigraph, where $a(m)$ is the least independence number among triangle-free graphs of order $m$. This implies a saving of order at least $\sqrt{x\log x}$ and matches the order of the existing example of Chapuy, DeVos, McDonald, Mohar and Scheide. A [finite counting version](elementary.md) avoids any asymptotic Ramsey input for the lower bound. It addresses the logarithmic factor in their fractional comparison, with no sharp-constant claim. For Tuza's original integral question it forces a candidate failure to have $8(x-k)\ge 4+a(k+1)$.
2. **[Pairing neighborhoods](density.md).** If $c$ edges are outside a triangle-independent set on $n$ vertices, pairing many independent neighborhoods simultaneously gives a cover of size at most $c-c^2/(2n^2)$. This improves the order in density of Liu and Zeng's single-pair estimate. It gives $2x-t\ge t^2/(8n^2)$ in simple graphs and versions for disjoint or fractionally packed vertex sets. A [local extension](local-ramsey.md) allows the better of the density and Ramsey estimates on each block separately.
3. **[Amplification and loss of information](amplification.md).** One integral failure would give dense regular Cayley graphs of diameter two with failure of size at least $N^2\exp(-C\sqrt{\log N})$, despite a triangle-free graphon limit, vanishing edge marks and many extensions of each small adjacency pattern. The proof credits earlier amplification and Heisenberg constructions. A polynomial rate in the normalized flag bound would suffice. Alternatively, use both root samplers and retain their overlap marks. This preserves the ratio at the cost of conditioning on events of vanishing density.
4. **[Failure of bounded exchanges](local.md).** A marked cover can exceed twice a *maximum* packing by exactly one, pass every exchange of a prescribed bounded size and cost less than the best cut-based cover. This persists with high connectivity, high codegrees and avoidability of every edge by an optimum packing. The marked cover is suboptimal. The graph is reducible by separating the triangle systems, so it does not refute the conjecture or tests that require full minimality.

**Review point.** The focused question was whether a one-unit failure survives in the chosen flag statistics and whether a finite correction can separate it. The two fractional estimates have independent value even though the integral problem is open. Prioritize mathematical review of the Ramsey argument. More examples of small root distributions alone will not bridge the remaining gap. The next integral question is whether, for graphs minimal under edge deletion, one can use compatibility between optimal covers and packings to bound the *difference* $2(x-k)-(2x-t)$. Estimating the packing loss in isolation is weak even for disjoint four-cliques.

## Small exact checks

Python 3.10 or later with the standard library is sufficient. In this directory run

```sh
python3 -B check.py
```

Expected and observed on Python 3.13.5 with assertions enabled

```text
PASS n=4 max_weight=3 cases=4096
PASS n=5 max_weight=1 cases=1024 triangle-independent signings=19091
PASS K4 slope test p=5 q=11 steps=24 ordered closed pairs=48
```

The script covers all labeled four-vertex edge capacities from zero to three, every labeled simple graph on five vertices, and every triangle-independent edge marking of those five-vertex graphs. It checks exact primal and dual LP certificates, integer cover and packing values, the ranked inequalities and conflict tests at each open step interval, and the global density estimates on simple five-vertex graphs. The last test checks step closure for one finite set of slopes. The program does not test the asymptotic sampling argument or serve as the proof of any general bound. The script and proofs share an author. [Search log and attribution](sources.md).
