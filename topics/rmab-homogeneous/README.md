# A fixed restless bandit where longer planning cannot recover the optimum

**Disproof.** [Gast and Narasimha, COLT 2025](https://proceedings.mlr.press/v291/gast25a.html), [Theorem 1, §4.1, (11), paper p. 7](https://raw.githubusercontent.com/mlresearch/v291/64bdf945f6cfa99074510575798ee2b985706172/assets/gast25a/gast25a.pdf#page=7). A six-state model satisfies Assumption 1 at every population size. Its stationary relaxation gives an unattainable guarantee. The prescribed controller can also lose a constant to a feasible stationary policy, even when both start in the same configuration.

**Formal verification** 🟩 Full · Lean 4.37.1 for the counterexample. [Statement](lean/FixedClaim.lean) · [Proof](lean/FixedResolution.lean) · [Rebuild and replay](verification.md#clean-build-and-kernel-replay)

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25735596.svg)](https://doi.org/10.5281/zenodo.25735596)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Blind review](blind-review.md) · [Related work](literature.md) · [Issue #830](https://github.com/ProgramComputer/open-math-research/issues/830)

## What goes wrong

The controller may activate half the arms. Two groups can alternate requests so that every request fits. The planning LP prefers a higher immediate reward that destroys this arrangement. Every arm now draws a fresh independent label. Even a very rare simultaneous request eventually eliminates the excess live arms. The loss is permanent. The example uses one transition table for all population sizes.

- [Theorem 1 and its proof, pp. 2–4](paper.pdf#page=2). The minimum overlap for prescribed words is $\rho_4=1/4$. The relaxation has value one. At $\epsilon=1/128$ and $N=6m^2$ with $m\ge30000$, the claimed lower bound exceeds $35/36$, an upper bound for every feasible policy from every starting configuration. This contradiction is independent of the terminal multiplier.
- With the valid zero multiplier and **every** positive horizon, the first decision is integral and forced. From the specified start at every positive even $N$, the controller earns at most $3/4$ per arm in the long run. A stationary policy earns $7/8$. These comparisons use expected time averages. The [verification record](verification.md) explains exactly how Lean handles limits and rounding.

The hypothesis tests action sequences fixed in advance. A feedback policy can observe the state before choosing an action. The example has multiple recurrent classes under some controls. It leaves open guarantees with additional communication or mixing hypotheses.

## Further results on paper

[Theorem 5 and Proposition 6](paper.pdf#page=5) compute the optimal feasible reward by a binomial quantile. It tends to $15/16$. The zero-price controller earns exactly $3/4$ at every horizon of at least two. The limiting difference is $3/16$. [Proposition 7](paper.pdf#page=6) gives the $3/4$ upper bound at all sufficiently long horizons for **each fixed terminal vector**. The threshold depends on the vector. These refinements have [independent mathematical and finite checks](review/finite-review.md) and no Lean or Rocq claim.

[EDGE-Public](https://github.com/LUOLINGc325/EDGE-Public/blob/e0d6e46dfac3c180f3fc95bdf736907bf8f8a02f/papers/heterogeneous-rmab-uniform-horizon/paper.en.md) previously disproved the heterogeneous uniform relaxation bound. The [separate three-state example](../rmab-horizon/README.md) also varies the model with population size. Here a single homogeneous model separates two feasible policies.

## Reproduction

From the repository root use Python 3.10 or later with assertions enabled. The two scripts use only the standard library. The manuscript check also requires Tectonic, Git, curl and network access.

~~~sh
python3 -B topics/rmab-homogeneous/review/reproduce.py
python3 -B topics/rmab-homogeneous/review/finite.py
python3 -B shared/manuscripts/check.py --build --links topics/rmab-homogeneous/paper.tex
~~~

Expect the independent count checks to pass through $N=10$, the phase check to pass for 111,264 triples, and a byte-identical PDF with all links confirmed. See the [pinned Lean instructions](verification.md#clean-build-and-kernel-replay) for the unrestricted counterexample.

ProgramComputer used OpenAI Codex for research, writing, formalization and agent-assisted review.
