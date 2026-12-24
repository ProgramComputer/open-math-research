# Blind review of the decreasing subgradient bound

24 December 2026. Independent, agent-assisted review of an anonymous manuscript and five Lean sources. I read the primary source and checked the written proof before reading the formal proof. I received no earlier verdict.

**Verdict.** The proof settles equation (26) of Conjecture A.3 for every horizon and every legal sequence of subgradients. I found no mathematical gap or extra assumption. The Lean theorem proves the full inequality in an equivalent formulation. I also verified a separate Lean deduction using the distance to the entire minimizing set.

## Exact question

I checked Goujaud, Taylor and Dieuleveut, [arXiv:2205.15033v1](https://arxiv.org/abs/2205.15033v1), 30 May 2022, [pp. 1–3](https://arxiv.org/pdf/2205.15033v1#page=1) and [Appendix A.3, pp. 17–18](https://arxiv.org/pdf/2205.15033v1#page=17). The objective is real-valued, closed, proper and convex on Euclidean space, with a nonempty minimizing set $X_{\ast}$. Definition 1.1 bounds the objective gap everywhere by $L/2$ times the squared distance to this set. Algorithm 6 uses $L>0$, $u_0=1$, the positive root in (28), and the step $1/(L u_{i+1})$ at $x_i$. The support inequality on p. 3 allows every subgradient at that point. Equation (26) asks for

$$
f(x_n)-f_{\ast} \le \frac{L}{2u_n}d(x_0,X_{\ast})^2.
$$

The word “lower” in the introductory sentence conflicts with the displayed sign. The surrounding discussion distinguishes the known worst-case lower example from the conjectured guarantee for every function. The manuscript follows the display correctly.

## Independent mathematical check

1. Dividing the gap and the chosen subgradient by $L$ preserves convexity, the support inequality and the stated update. Each fixed minimizer $p$ gives the upper bound $F(y)\le \lVert y-p\rVert^2/2$. The final comparator can be a nearest minimizer of $x_0$. No unique minimizer of the objective is required.
2. Squaring (28) gives $u_{i+1}(u_{i+1}-u_i)=2$. For $U=u_n$, the branch $B_i\ge 1$ decreases from $U$ to $1$. Adjacent subtraction gives $q_{i+1}(B_i+B_{i+1}-1)=2U$. The positive factor multiplying $q_{i+1}$ decreases and is less than $2U$, so $q_{i+1}\ge q_i$ even at the first step. For $n>0$ the penultimate root is $2$, hence $q_n=U$. Writing $b=B_{i+1}$ and $y=u_{i+1}$, the comparison $b\ge 1+U-y$ is valid since $1\le y\le U$. Now $by\ge b+y-1\ge U$ forces $a_i\le1$ by the adjacent equation. This sign is essential.
3. The comparison at every test point propagates by convexity with weight $q_i/q_{i+1}$. The displacement cancels exactly because $a_i/q_{i+1}=1/u_{i+1}$. Testing at $p+v_i$ gives the claimed lower bound on the inner product with $z_i-p$. This uses only the subgradient chosen at $x_i$.
4. The support inequality at $x_i$, evaluated at $x_{i+1}$, bounds $F_i-F_{i+1}$ from above. Multiplying by $2c_{i+1}=a_i u_{i+1}(1-a_i)\ge0$ gives the required direction even if the objective increases. In the potential difference, $B_i-B_{i+1}=a_i$ cancels the $H_i$ terms. The remaining coefficient of $F_i$ vanishes on inserting $c_j=B_j q_j-U$. At $y=z_n$ the final comparison and quadratic upper bound yield $2U F_n\le P_n\le P_0$. No oracle call at $x_n$ is needed. For $n=0$ the initial comparison is equality and the conclusion is exactly the growth bound.
5. In the scalar Huber example, $x_n=(U+1)/2\ge1$, and all earlier iterates also lie on the branch with derivative $L$. Thus the gap is $LU/2$, equal to the right side. The starting point may depend on the horizon. This establishes sharpness in the stated sense.

## Lean coverage and independent checks

I rebuilt the five supplied files with the supplied test script and inspected the printed declarations of `Growth.Claim` and `Growth.lastIterate`. The local compiler reported Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`. With the supplied dependency environment the commands were

```sh
for m in Question Weights Potential Transfer Solution; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done
```

`Question.lean` uses a real inner product space, quantifies over every minimizing comparator, and expresses convexity and the subgradient directly. This includes each Euclidean dimension. Dropping closedness strengthens the implication. The sequences have constraints only through the queried prefix, so an arbitrary finite run can be extended by arbitrary unused entries. The recurrence, step index, output, scale and coefficient all match (26)–(28). `Weights` proves positivity and the balance identities. `Potential` proves the normalized estimate with one comparator. `Transfer` proves the scaling and `Solution` applies it to that estimate.

For each minimizer $p$, the distance is at most $\lVert y-p\rVert$. Conversely, bounding a fixed quantity by a positive multiple of every squared comparator distance bounds it by the same multiple of their infimum. To check this conversion separately I wrote `DistanceCheck.lean` during review. Its `Review.equation26` uses the infimum of the actual norms over all minimizers in both hypothesis and conclusion. It derives the hypothesis for each individual minimizer and applies the reverse implication by taking the square root and a greatest lower bound. The source's minimum agrees with this infimum. The check used `lean -DwarningAsError=true ../DistanceCheck.lean` from the module directory. This separate test did not modify any submitted proof file.

Both `Growth.lastIterate` and `Review.equation26` reported exactly `[propext, Classical.choice, Quot.sound]`. I found no missing case of (26). The submitted theorem does not claim a formal Huber equality example, the auxiliary asymptotic (29), or superiority to other methods. This review did not perform an independent-kernel replay or audit release pins.

## Exposition

The manuscript stands on its own. The average-versus-last-iterate distinction explains the problem. The comparison, the change of test point, and the potential cancellation are sufficiently explicit for a graduate reader. The sharpness example shows what fixes the constant. I found no blocking readability issue.

Two small improvements would help. Before introducing $B_i$, preview the terminal target $U F_n\le F(z_n)+H_n$ and the need to control $\lVert z_n-p\rVert^2+2H_n$. This makes the coefficient conditions less abrupt. Also, a single line can explain the rate attached to the conjecture. Since $u_i$ increases without bound by the step identity, $u_{i+1}^2-u_i^2=4-4/u_{i+1}^2$ tends to $4$, so averaging yields $u_n/\sqrt n\to2$. This is context for the finite guarantee.

The arXiv source suffices for the statement and the example. The additional HAL thesis link denied access during this review, so I could not check its page or numbering. The final bibliography should give the full thesis title. I assessed the supplied TeX source, without a rendered PDF.
