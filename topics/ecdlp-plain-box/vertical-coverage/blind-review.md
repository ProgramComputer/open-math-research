# Blind review of the distinct chord sums bound

**Verdict.** Pass for the stated finite field inequality. I found no mathematical gap or mismatch between that inequality and the statement of `Vertical.coverage`. This is partial progress on the plain box problem. The quantifier over the constant coefficient and the restriction to two summands both leave parts of the original question open.

This was an independent, agent-assisted blind review of the anonymized argument and nine Lean source files. I checked the supplied copy of Kaarel Kaarelson, [*A Fast Algorithm for Elliptic-Curve Discrete Logarithms*, version 2, November 1, 2026](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/v2/paper.pdf#page=56). I did not build the Lean files, inspect a compiled export, replay a kernel check, or assess novelty.

## Scope of the source question

Section 11, problem 1, p. 56 asks about a lower bound for coverage on the given model with $u=1$. For a fixed summand count $r\ge 2$, the desired positive fraction should be uniform in the prescribed nonsingular model over sufficiently large prime fields. Theorem 3, p. 28 varies an isomorphic model via rescaling. Here $A$ stays fixed and $b$ varies, which can change the isomorphism class.

For $r=2$, Definition 3.1, p. 13 requires affine inputs with different abscissas and the indicated affine sum. The chord formulas in the submission give precisely that sum, including when an input has ordinate zero. The interval $[1,\lfloor\sqrt p\rfloor]$ used for coverage on p. 25 has the required size $m$. The result also supplies a lower bound for the box including zero in Definition 3.1, since enlarging the input set preserves represented targets.

## Mathematical checks

Write $m=|S|$. The count of points above $x$ is $1+\chi(f(x)+b)$ even at a zero of the cubic plus the shift. For unequal translates the difference of two squares has exactly $p-1$ solutions by choosing a nonzero difference and solving for the sum. Subtracting the constant contribution $p$ gives correlation $-1$. The equal-translate value is $p-1$. Thus the variance sum is $pC-m^2$ with $C$ the ordered count of equal cubic values, at most $3m$ by the monic cubic root bound. Whenever $4h_b\lt m$, the absolute deviation exceeds $m/2$. This accounts for at most $12p/m$ shifts. At equality $4h_b=m$ the other case still works since $h_b\ge 6$ and $h_b(h_b-3)\ge m^2/32$.

For a retained pair $t=(x,u)$, unequal cubic values force $x\ne u$ and $K=\lambda(y+v)\ne 0$. In particular $L_t(z)=\lambda^2\ne 0$. Squaring the identity for $K$ gives

$$
4b=K^2/L_t(z)-2F+D L_t(z).
$$

This recovers the shift even if the chosen ordinates vary with it. If two pairs give the same abscissa **at the same shift**, cross multiplication gives the stated cubic or lower degree polynomial. Its vanishing identically would first force equal sums by evaluating at the first pole, then equal squared differences by cancelling the common linear factor and comparing quadratic coefficients. Since $2$ is invertible, these invariants determine the unordered pair. Thus different unordered pairs collide for at most three shifts. The same-shift qualification matters here and is exactly what the energy counts.

The two orderings together cost at most $2p$ per first pair. Adding at most $3m^2$ for all other partners gives total energy at most $5pm^2$. Each abscissa counted in the image has a witnessed point, by the third intersection with multiplicities and reflection of the line ordinate. This polynomial argument survives singular members. Cauchy–Schwarz therefore gives $m^4\le 1024 T E_b$ for every remaining exceptional shift. Summing and adding the sparse shifts gives precisely the claimed constants, including when $T=0$.

The floor in the real threshold is valid by integrality. For $m=\lfloor\sqrt p\rfloor$, $m^2\ge p/4$ and the group has at most $3p$ points. The stated fraction $1/(61440\kappa)$ follows outside the exceptional set on nonsingular members. The exceptional fraction $12/m+1/\kappa$ uses **all** shifts as denominator. At most two roots of $4A^3+27b^2$ must be excluded for the group interpretation. For fixed $\kappa$, this upper bound on the exceptional fraction tends to $1/\kappa$.

## Check against overgeneralization

For $p=577$, $A=0$, take all cube roots in the field of the eight values $1,3,8,9,11,14,19,20$. Direct enumeration gives $m=24$. At $b=218$ every one of those eight values $d$ satisfies $(d+b)^{288}\equiv -1\pmod{577}$. Thus this nonsingular member has no inputs over that set. I checked all shifts of this example by enumerating the input points and their distinct-abscissa chords. The inequality holds. The example illustrates the role of exceptional shifts for arbitrary sets and says nothing against the prescribed interval conjecture.

## Formal coverage

`VerticalStatement.lean` quantifies over every prime $p\gt 3$, fixed $A$ and $S$ satisfying $24\le |S|$ and $|S|^2\le p$, and every natural threshold. Its `represented` predicate includes the target equation, both input equations, both membership conditions, distinct abscissas and the two chord coordinates. Filtering the full product counts distinct affine targets, with no nonsingularity restriction.

I traced `VerticalSolution.lean` through `VerticalCore`, `VerticalChord`, `VerticalTarget`, `VerticalEnergy`, `VerticalVariance`, `VerticalMoment` and `PrimeCorrelation`. The character correlation hypothesis of the general moment lemma is discharged in `sparse_bound`. The chosen ordinates are used with existence witnesses, and `actual_target` proves the needed inclusion in the projection of the full target set. The proof of `collisions` injects shifts into polynomial roots. The final sum cancels a positive factor $|S|^2$. I found no admitted steps or additional mathematical assumptions in these sources.

The theorem `Vertical.coverage : Prescribed.Statement` covers the whole integer inequality from the coordinate definitions. Its statement stops there. The identification with group addition on nonsingular curves, the real threshold corollary and the resulting proportion of the group are paper deductions.
