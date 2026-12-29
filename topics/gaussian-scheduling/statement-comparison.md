# Independent statement comparison

Marcos M. Vasconcelos and Urbashi Mitra, [Observation-Driven Scheduling for Remote Estimation of Two Gaussian Random Variables](https://doi.org/10.1109/TCNS.2019.2900864), IEEE Transactions on Control of Network Systems 7(1), 232–244, March 2020. See [§II, Problem 1, and §III, Definitions 1–2, p. 234](https://mullervasconcelos.github.io/Resources/ODSS.pdf#page=3) and [§III, Theorem 1 and Remark 3, p. 235](https://mullervasconcelos.github.io/Resources/ODSS.pdf#page=4).

[Sensor.Claim](lean/GaussianClaim.lean) asks for a strict improvement over max-scheduling with mean-estimation for two independent standard normals. This selects unit variances and zero correlation in (2)–(3). A witness would refute the global optimality conjecture in Remark 3 for the pair in Theorem 1.

* Equations (4)–(6) give the information available to each agent. The deterministic scheduler sees both observations. The packet contains the chosen label and that reading alone. The estimator sees only this packet and produces two real estimates. The specification requires both functions to be measurable. The Boolean label is discrete, with `true` for sensor one.
* Equation (7) uses the sum of squared coordinate errors. The specification integrates that sum against $e^{-x^2/2}e^{-y^2/2}/(2\pi)$ over the plane. This is the product of the two standard normal densities. It requires integrability of each weighted loss to exclude Lean's default zero integral for a nonintegrable function.
* Equations (11)–(12) select sensor one when $|x|\ge |y|$, including ties, reproduce its reading or that of sensor two as appropriate, and fill the missing coordinate with zero.
* Equation (8) compares all pairs. The strict reverse inequality for one competitor suffices. The separate comparisons (9)–(10) hold one policy fixed. A joint improvement leaves Theorem 1 intact. The specification neither identifies an optimizer nor addresses positive correlations.

An agent prepared this statement directly from the paper before examining any proposed policy or proof. It uses the explicit joint density and does not assert a separate theorem about random variables on an abstract probability space. This is a specification only. No Lean proof, compilation or kernel replay is claimed here.

The reference sources were Lean 4.37.1 and mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The SHA-256 digest of `GaussianClaim.lean` at specification time was `24e174396d6dcf91423fc2b85e36b612b449fe02d285c58ae545737de0c59767`.
