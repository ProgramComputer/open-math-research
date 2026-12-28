# Which allocation estimate was open?

[Issue 819](https://github.com/ProgramComputer/open-math-research/issues/819) records selection, alternatives and the initial search. Both screening and the renewed check were on 28 December 2026 UTC.

The claim appears in [Aveklouris, Vlasiou and Zwart, Stochastic Systems 12 (2022), 151–180](https://doi.org/10.1287/stsy.2021.0084), [p. 158, §3, after Lemma 3.1](https://ris.utwente.nl/ws/portalfiles/portal/283186164/stsy.2021.0084.pdf#page=9). The [publisher text](https://pubsonline.informs.org/doi/pdf/10.1287/stsy.2021.0084#page=8) and university copy both allow the resistance-to-reactance ratio to decrease along paths. The conjecture removes the condition about strictly positive determinant multipliers. Theorem 3.1 proves continuity. The conditional Lipschitz bound and the polyhedral linearization do not answer the question.

[Aveklouris's thesis (28 January 2020), §§5.3 and 5.11](https://pure.tue.nl/ws/portalfiles/portal/145233555/20200128_Aveklouris.pdf#page=139) and [arXiv:2004.05637v1 (12 April 2020), §3](https://arxiv.org/pdf/2004.05637v1#page=7) ask the question under a constant ratio. That restriction is substantive. The example uses ratios $2,1,1$. The [earlier monotonicity result](../ev-line/README.md) addresses a different property of per-vehicle rates.

[Robinson's example as presented by Mestres, Allibhoy and Cortés, arXiv:2311.13167v5 (6 August 2024), Example 3.1](https://arxiv.org/pdf/2311.13167v5#page=9) illustrates how two paths can refute a local Lipschitz estimate in a parametric quadratic program. It does not realize that phenomenon in the charging equations. Here the constraints enforce power balance and the only varying parameters are the fluid populations.

## Search record

We checked the authors, title, identifiers, AC allocation, sensitivity, strict complementarity, fluid uniqueness, optimal aggregate power and Lipschitz or Hölder continuity in web and arXiv results. The [OpenAlex citation query](https://api.openalex.org/works?filter=cites:W3015571819) returned five titles on renewal processes, proportional fairness, hybrid charger pricing, fluid pricing and reinforcement learning. The title screen gave no indication of a resolution. We did not inspect every citing work in full.

GitHub issue, repository and code searches at selection and again before publication included

```text
"Aveklouris" "Lipschitz"
"2004.05637" "Lipschitz"
"stsy.2021.0084" "counterexample"
"charging network" "strict complementarity"
"AC power flow" "Lipschitz" "allocation"
"stsy.2021.0084" "sensitivity"
"charging" "power flow" "Lipschitz" "Zwart"
"fluid model" "aggregate allocation" "Lipschitz"
"charging network" "Lemma 3.1" "Lipschitz"
```

Only this project's tracking issue appeared. Indexed X searches gave no relevant announcement. Direct X Latest searches in Chrome explicitly returned no results for the first pair at selection and for the second pair at the renewed check.

```text
(Aveklouris OR "2004.05637" OR "stsy.2021.0084") (Lipschitz OR sensitivity OR complementarity)
("charging network" OR "EV charging") "Lipschitz" (allocation OR "AC power flow")
("A Fluid Model of an Electric Vehicle Charging Network" OR Aveklouris OR "2004.05637") (counterexample OR Lipschitz OR sensitivity)
(Lipschitz OR Hölder) ("aggregate power" OR "EV charging") (conjecture OR counterexample OR "strict complementarity")
```

We found no earlier resolution of the journal claim. Indexes may omit private work, new reports or different terminology.
