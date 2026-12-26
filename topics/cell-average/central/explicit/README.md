# Explicit localization of a possible failure in even half degree

Supporting result for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). No Lean or Rocq verification.

**Explicit cutoff.** The [real radial certificate](integral/README.md) excludes the remaining interior triples when $N\ge 2^{20}$ and hence proves the square assertion for every even $n\ge2^{20}$ at all weights. It uses both of the supporting results below.

**Updated bound.** For $N\ge9460$ the [sharper estimates](sharpen/README.md) put both radii strictly between 1 and 512 for all $0<t\le1$. This supersedes the following bound for large orders. The projection and transfer formulas below are still used in its proof.

[Uniform comparison with a radial integral](limitgap/README.md) bounds the error of both normalized tests throughout this bounded region. At every $N\ge 2^{22}$ the error is below $.074$. See the [independent mathematical review and tests](limitgap/review.md). This step does not establish the sign of the integral.

[Interpolation in the order](compact/analytic.md) bounds the error between sampled odd values of $N$ at fixed scaled angles, weight and spectral shift. It reduces the number of orders to sample on each doubling interval. This does not certify signs at the sample orders or interpolate the spectral root. See the [independent review of the interpolation theorem](compact/review/review.md).

**Original proposition.** In the even case of the [continuation argument](../path.md), take $n=2m\ge4$, $N=n+1$, $0<t\le1$ and the [effective bend](../effective-even/horizontal.md). At every simultaneous zero of $Q,G,W_e$ with $0<s,r<1$,

$$
\max(N\sqrt{1-s^2},N\sqrt{1-r^2})<1.16\cdot 2^{24}.
$$

Here $Q$ is a multiple of the extremizing polynomial, $G$ is the auxiliary node polynomial, and $W_e$ is the integrated determinant. Thus, uniformly in the weight, a first failure for large $n$ must lie near a corner of the square. This is a bound on the location of an obstruction. It gives no upper bound on the degrees still to check in the conjecture.

**Proof.** For $1/4\le t\le1$, the [two projections](projection.md) give, at a triple, the identity $0=B_0+S_1+S_2$. Choose the order as in Section 2 there. The row radius $R$ and column radius $S$ are the two arguments of the maximum, with $S\le1.16R$. If $R\ge2^{24}$ the [leading term](heads.md) is greater than $.23$, whereas the [mixed sums](mixed.md) have combined magnitude below $.22$. This contradiction proves the result. The [small-weight argument](small.md) extends the exclusion to $0<t<1/4$, including the part of the path before the weight reaches the central range. Both estimates use the [normalized transfer inequality](transfer.md) to keep the losses small when moving between widely separated polynomial degrees. $\square$

See the [independent agent-assisted review](review/review.md). Run `python3 -B review/checks.py` with Python 3 and assertions enabled for the rational checks of the numerical margins. The expected final line is `PASS`.

## Additional checks

Run the [regression test](check.py) with Python 3 and assertions enabled.

~~~sh
python3 -B check.py
~~~

Expect `Exact projection comparisons: 96`. The script computes both transferred expressions and the original projections on rational data. Away from the common nodes it retains the term with $g(r)/r-F$ in the transfer of the mixed columns and checks the difference from the original scalar after subtracting

$$
\rho(g(r)/r-F)\Phi(1)J(D_n).
$$

This term vanishes on the node equations. The samples test algebraic identities at arbitrary spectral shifts. They are not claims that the samples solve those equations. The proof of the bounds does not depend on this program.
