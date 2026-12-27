# Line networks and the monotonicity of charging rates

The initial screening and the renewed check on 27 December 2026 UTC found no previous resolution of the line conjecture. The [tracking issue](https://github.com/ProgramComputer/open-math-research/issues/814) records the selection criteria. Searches cannot establish priority.

The broader AC assertion appears in [Aveklouris, Vlasiou and Zwart, 15 November 2017, version 1, p. 5](https://arxiv.org/pdf/1711.05561v1#page=5), after Definition 2. [Version 3](https://arxiv.org/pdf/1711.05561v3#page=5) retains the definition and omits that assertion. The later tree counterexample has a branch.

## Exact conjecture and attribution

Angelos Aveklouris, Maria Vlasiou and Bert Zwart, *A Fluid Model of an Electric Vehicle Charging Network*, [arXiv:2004.05637v1](https://doi.org/10.48550/arXiv.2004.05637), submitted 12 April 2020, manuscript dated 14 April. See [§6, Definition 6.1 and following conjecture, printed p. 12](https://arxiv.org/pdf/2004.05637v1#page=12), repeated [§6.1 p. 13](https://arxiv.org/pdf/2004.05637v1#page=13). For every line governed by [§§2.2, 2.4–2.4.1, pp. 3–6, (2.1)–(2.7)](https://arxiv.org/pdf/2004.05637v1#page=5), does $0<y\le z$ imply $p_{ij}(y)\ge p_{ij}(z)$ for every station and type? The $p_{ij}$ are optimal power **per vehicle** under the simplified AC model, maximizing $\sum_{ij}z_{ij}u_{ij}(p_{ij})$ with charging caps, station loads, voltage bounds, subtree losses and rank-one positive semidefinite edge blocks. The voltage floors and ceilings in (2.5) are indexed by station. The authors single out two nodes as known and exhibit a branching tree counterexample. They impose a common floor for that example only. Reversing the inequality with larger counts at one point of a path suffices to disprove the general formulation. The disproof leaves the common-floor specialization open.

The line formulation already appears in [Aveklouris, Eindhoven thesis, 28 January 2020, §5.6, Definition 5.6.1 and following paragraph, printed p. 135](https://pure.tue.nl/ws/portalfiles/portal/145233555/20200128_Aveklouris.pdf#page=146). The PDF image there has $\ge$, although one text extraction reverses the sign. The [2022 journal version](https://doi.org/10.1287/stsy.2021.0084) retains [the model, pp. 154–156](https://ris.utwente.nl/ws/portalfiles/portal/283186164/stsy.2021.0084.pdf#page=6) but omits the invariant analysis and line conjecture. Its p. 158 conjecture concerns Lipschitz continuity.

* A proof would justify the monotonicity assumption for the convergence implication in v1 Proposition 6.2 on lines. A disproof would prevent using path topology alone for that comparison. Failure of monotonicity does not refute convergence, electrical feasibility or stability. The [authors' earlier paper](https://doi.org/10.1109/TCNS.2019.2915651), [Definition 2 and Proposition 1](https://arxiv.org/pdf/1711.05561#page=5), uses the same property conditionally. [Borst, Egorova and Zwart, Proposition 5, printed p. 544](https://doi.org/10.1287/moor.2013.0618) covers communication-network capacities under Assumption 2. It does not give the AC voltage-loss statement. [Christianen et al.](https://doi.org/10.1007/s11134-023-09873-z) compare stability regions, a different statement.

* Operational benchmark for an EV-control analyst deciding whether a high-occupancy scenario gives conservative per-car rates. [Carvalho, Buzna, Gibbens and Kelly](https://doi.org/10.1088/1367-2630/17/9/095001) recompute proportional fairness or max flow after changes on [SCE 47- and 56-bus models, pp. 8–9](https://arxiv.org/pdf/1501.06957#page=8). Compare paired optimizations on path feeders under identical limits. One certified strictly positive $p_i(z)-p_i(y)$ invalidates that universal shortcut. This is a model guarantee, with no evidence that operators use that shortcut or that any deployment benefits. A weighted example alone does not decide the unweighted benchmark.

## Search record

* Web and arXiv full text included `"line network" "monotonicity" Aveklouris AC power flow electric vehicle charging conjecture`, `"line network" "monotonicity" DistFlow charging networks monotone power allocation "AC"`, `"A Fluid Model of an Electric Vehicle Charging Network" monotonicity "invariant"`, `"EV charging" "monotone" "proportional fairness" power allocation stochastic line network fluid limit`, `"Monotonicity" "proportional fairness" EV charging "population monotonicity"`, `"Line distribution network" charging "monotone" "stochastic load demands"`. Checked relevant primary texts above. [OpenAlex citing works](https://api.openalex.org/works?filter=cites:W3015571819) gave 5 for the 2022 paper and [32](https://api.openalex.org/works?filter=cites:W2770373501) for its predecessor, screened by title and selected text. Semantic Scholar listed two for arXiv. Citation indexes are incomplete.

* Checked ProgramComputer/open-math-research issue and PR titles across all states with gh. No overlap. GitHub CLI issue and repository searches for `"Aveklouris" monotonicity`, exact title, `"2004.05637"`, `"EV charging" "monotonicity" "allocation"`, `"line network" "monotonicity" "charging"`, `"AC power flow" "monotonicity" "charging"` gave no hits. Code search by author with monotonicity, title, arXiv ID and EV charging with monotonicity and allocation found only four [arXiv listings](https://github.com/Lyken17/arXiv-stats/blob/f6353cf852341d01c507d4e5cf6e5f2e50bca17d/info/20-Apr/15/paper_info.json).

We repeated web searches for the authors and identifiers with `counterexample`, `nonmonotone`, `proportional fairness`, `charging networks`, `feeder`, `line`, `power flow` and `Definition 6.1`. Renewed GitHub issue, repository README and code checks used `"2004.05637" "monotonicity"`, `"Aveklouris" "line network"`, `"EV charging" "nonmonotone"`, `"charging" "Definition 6.1" "feeder"` and `"Layered stochastic networks" "monotonicity"`. Only our tracking issue surfaced.

Indexed X searches combining the authors, title, identifiers and allocation terms gave no relevant announcement. In direct X Latest searches in Chrome, the first three queries at selection returned explicit empty results. In the renewed check the fourth returned [a 2017 announcement](https://x.com/MathPaper/status/931046650520395777) linking to the earlier paper checked above. The fifth explicitly returned no results.

```text
(Aveklouris OR 2004.05637) (monotonicity OR monotone OR charging)
"EV charging" ("monotonicity" OR "line network") (allocation OR voltage OR fairness)
"A Fluid Model of an Electric Vehicle Charging Network"
(Aveklouris OR 2004.05637 OR 1711.05561) (monotone OR monotonicity OR charging)
"EV charging" (monotonicity OR nonmonotone) ("power flow" OR feeder OR "line network")
```

Searches can miss differently worded, unindexed and private material. See the [source comparison](review/reconstruction.md) for the precise role of station-specific floors.
