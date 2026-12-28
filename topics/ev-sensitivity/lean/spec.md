# Independent statement comparison for issue #819

I specified [`Sens.Counterexample`](LQuestion.lean) from the published equations, the assigned network parameters and [issue #819](https://github.com/ProgramComputer/open-math-research/issues/819), before inspecting any proposed proof. This was an agent-assisted specification check. It covers the statement only.

Angelos Aveklouris, Maria Vlasiou and Bert Zwart, [*A Fluid Model of an Electric Vehicle Charging Network*](https://doi.org/10.1287/stsy.2021.0084), *Stochastic Systems* 12 (2022), 151–180, ask after [Lemma 3.1 in §3, p. 158](https://ris.utwente.nl/ws/portalfiles/portal/283186164/stsy.2021.0084.pdf#page=9) whether the aggregate optimizer remains Lipschitz for the AC model without assuming strictly positive multipliers for the edge determinant constraints. The local interpretation in the lemma requires one bound for **every pair** in some neighborhood of each positive input. A failure of this local property also precludes a global bound.

## Input and utility

[Sections 2.2–2.4, pp. 153–154](https://ris.utwente.nl/ws/portalfiles/portal/283186164/stsy.2021.0084.pdf#page=4) allow one class on a rooted tree. Here bus 0 feeds bus 1, bus 1 feeds bus 2, and bus 2 feeds buses 3 and 4. The respective resistance-to-reactance ratios along either path are $2,1,1$, as required in §3. Each coordinate of `Population` lies strictly between 0 and 100. These positive real inputs are interior to the authors’ orthant and also fit stations with 100 parking spaces each.

The same utility serves all four stations. The imported `EV.Admissible` in `EQuestion.lean` requires strict increase and strict concavity on the nonnegative half-line, two derivatives at every positive argument, and a first derivative tending to positive infinity at zero from the right. Strict concavity and a finite value at zero select a subclass allowed in §2.4. No evaluation at negative rates enters the program.

## Feasibility and optimality

The following comparison uses [§2.4.1, pp. 155–156](https://ris.utwente.nl/ws/portalfiles/portal/283186164/stsy.2021.0084.pdf#page=6).

* In (2.1) and (2.7), write $x_i=\Lambda_i=z_i p_i$. Positive $z_i$ makes this substitution invertible. With unit charging cap and station limit 100, `Feasible` imposes $0\le x_i\le z_i$ and $x_i\le 100$. The objective `value` sums $z_i u(x_i/z_i)$.
* In (2.2)–(2.4), `W` records the four squared nonfeeder voltages and four off-diagonal matrix entries. The feeder diagonal is $324$. The diagonal floors in order are $196,100,64,64$, and every upper bound is $324$. Each symmetric edge matrix thus has positive diagonals. Its determinant is nonnegative exactly when it is positive semidefinite, and zero exactly when its rank is one.
* Every edge internal to a receiving subtree has resistance and reactance both equal to one. Its active and reactive losses therefore both equal $h_{ij}=(W_{ii}-2W_{ij}+W_{jj})/2$, encoded by `loss`. Edge 01 is incoming to bus 1 and does not belong to any receiving subtree. Its reactance $1/2$ enters the reactive term of the first balance. After collecting terms, `Balance` gives the four equations

$$
\begin{aligned}
W_{01}-W_{11} &= x_1+x_2+x_3+x_4+\tfrac32(h_{12}+h_{23}+h_{24}),\\
W_{12}-W_{22} &= x_2+x_3+x_4+2(h_{23}+h_{24}),\\
W_{23}-W_{33} &= x_3,\\
W_{24}-W_{44} &= x_4.
\end{aligned}
$$

* In (2.5)–(2.7), `Optimal` requires a feasible rank-one witness. It compares its value with that of every real feasible aggregate and matrix tuple in the relaxation. Equality forces the same aggregate. The comparison includes all rank-one competitors, so it also applies to the original program. It does not presume exactness of the relaxation or uniqueness of the voltage tuple.

## Quantifiers and norm

The utility and the center are fixed before the radius and the proposed Lipschitz constant. Both inputs lie within the radius, and each has a unique optimal aggregate certified by `Optimal`. Equal inputs would force equal outputs, contradicting the strict violation. The statement needs no preselected optimizer at the center. Any locally Lipschitz optimal allocation map there would have to agree with both certified outputs.

[Section 2.1, p. 153](https://ris.utwente.nl/ws/portalfiles/portal/283186164/stsy.2021.0084.pdf#page=4) uses the maximum norm. The sum of coordinate differences in absolute value satisfies

$$
\lVert h\rVert_{\infty} \le \lVert h\rVert_{1} \le 4\lVert h\rVert_{\infty}.
$$

A maximum-norm estimate with radius $r \gt 0$ and constant $L \gt 0$ would therefore imply a sum-norm estimate with radius $r$ and constant $4L$. These are among the choices quantified in `Sens.Counterexample`. This comparison does not address uniqueness of the fluid dynamics, the linearized model, or the conditional conclusion of Lemma 3.1.

The statement compiled with Lean 4.37.1 and warnings treated as errors. The SHA-256 of the independently specified `LQuestion.lean` was `1d828619e9d2a927e8d7eb959e8e072485c125125173b4f16f86ace3055683f1`.
