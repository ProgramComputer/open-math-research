# Independent review of the degree recurrence

**Agent-assisted mathematical review, 26 December 2026.** I checked Proposition 1 of `layers.md` against [Cui, Ding and Wu, arXiv:2212.05045v1, §3.7, Conjecture 3.2, printed p. 20](https://arxiv.org/pdf/2212.05045v1#page=20). I also checked the weight convention in (3.20), the ratio in Lemma 3.20 and the attainment requirement in Problem 3.21. The reviewed revision has SHA-256 `0a65ccfd820cd039157f56fb8d83926140c075237779ca05df0ad37365bf6e21`. I used [the supporting files at commit c57d3a9](https://github.com/ProgramComputer/open-math-research/tree/c57d3a965051aece5f26b5c5823d5025e4d83061/topics/cell-average/central). These supply the angular optimizer theorem, the auxiliary annihilation identities in `central/path.md` and `central/bend/bend.md`, and the scalar and kernel bounds in `central/path.md` and `central/criterion.md`.

**Verdict.** Proposition 1 passes as a sufficient test at fixed parameters. Its converse holds for the specified full set of distinct common zeros with coprime leading forms. No general positivity conclusion follows from this reduction. A failure may exclude just one choice of the auxiliary polynomial. The last two exact checks below exhibit that distinction. This review covers a partial result and is neither a blind publication review nor a Lean or Rocq verification.

## 1. Original optimization and initial moments

Write $K$ for the source's total degree to avoid confusion with the descending index $k$ of the recurrence. After exchanging coordinates if needed, set $s=|\theta|$, $t=(1-s)/(1+s)$ and $n=\lfloor K/2\rfloor$. The source denominator becomes $(1+s)(X+tY)(p)$. With $z$ the maximum of $(X+tY)(q^2)/C(q^2)$, a positive representation of $L=C-(X+tY)/z$ yields

$$
\phi(p;\theta)\ge \frac{1}{(1+s)z}
$$

for every nonnegative polynomial with nonzero denominator. The source assigns $+\infty$ at zero denominator. The nonzero maximizing $q$ has positive area norm and $z>0$, so $q^2$ has positive denominator and attains the displayed bound. This proves both requested assertions at each successful parameter, for $K=2n$ and $K=2n+1$. The test uses $n\ge2$ and $0<t\le1$. The one-sided endpoint $t=0$ and small half-degrees require separate results. The analysis concerns total degree.

The residual square form is positive semidefinite by definition of $z$. Its kernel consists of the maximizing eigenspace. The angular theorem identifies this space and the degree of each generator, so the restriction through degree $n-1$ is strictly positive. The top coefficients needed for the nondivisibility argument are positive by the positive Legendre eigenvector for $t>0$. At equal weights and odd $n$, the two kernel vectors have different coordinate parities. All kernel vectors pair to zero with every polynomial of degree at most $n$ by polarization.

For $d_B=n+1$, each product summand for even $n$ of $B_e$ is orthogonal for $\mu_a\otimes\mu_b$ to all monomials through $n-1$ because at least one exponent is too small. The corner correction is zero. For odd $n$ and $t<1$, only multipliers $g$ even in both variables matter. The reproducing term $ab\thinspace yR$ pairs to $ab\thinspace g(1,1)$ under product integration since $yg$ belongs to the reproducing block. This cancels the corner correction because $B(1,1)=1$. For $d_B=n$ both rows are kernel vectors. These degree ranges give every required relation through $2n$.

## 2. Quotient, rank and positivity

The leading forms cannot be multiples. For odd $n$, the pure $y$ term of $B_{d_B}$ is nonzero, including at $t=1$ by exchange. For even $n$, a possible linear multiplier must be proportional to $y$ by parity. In $B_{n+1}/y$ the two pure coefficients have opposite signs since $e<1$ and either $n\ge4$ or $e=0$. This rules out proportionality to $q_n$.

If the leading forms share a greatest common divisor of degree $u\ge1$, then $u\le n-1$. At degree $r=n+d_B-2$ the space of relations between the two families of multiples has dimension $u-1$, by cancelling the divisor and using coprimality. Hence the span contains all degree $r$ multiples of the divisor. A degree $(n-1)$ multiple gives a left null vector of $R_{n-1}$. Conversely, for coprime forms a homogeneous class in any degree below $r$ killed by both coordinates must vanish. The putative syzygy obtained by comparing $yx f$ and $xy f$ would have degree less than $n+d_B$, below the first possible nonzero syzygy degree. Iteration gives a nonzero top pairing from every nonzero homogeneous class. Since the top space has dimension one, any nonzero annihilator $h$ works.

Coprimality permits cancellation of highest terms of inhomogeneous ideal combinations by subtracting a multiple of $(B,-q)$. Iteration preserves the target polynomial and lowers the maximum summand degree. This proves the required filtration statement, with dimensions $d+1$ below $n$, $r-d+1$ from $n$ to $r$, and zero thereafter. Thus every class has a representative through $r\le 2n$, and all relations on moments through $2n$ are accounted for. The quotient functional $T$ is uniquely determined. In particular, above $2n$ the pairing uses multiplication in the quotient followed by $T$. Raw area and boundary averages need not obey the ideal relations at those higher degrees.

This also supplies the needed extension without a flatness assumption. In degree $n$ the kernel of the projected Gram block is precisely the span of the leading forms of the degree $n$ generators. Its quotient is positive definite. The range of $R_{r-n}^{\mathsf T}$ is therefore the range of $H_n$. If $H_n=R^{\mathsf T} W R$ with $R$ surjective, the identity $H_n H_n^- H_n=H_n$ gives $R H_n^- R^{\mathsf T}=W^{-1}$. At $d_B=n+1$, $J_n$ has rank $n$ and order $n+1$, so it must never be inverted.

## 3. Recurrence and recovery of the nodes

The layer of degree $d$ is orthogonal to the filtration through $d-1$ and has reflection sign $(-1)^d$. Indeed reflection acts by this sign on the leading class and preserves the orthogonal complement. The difference lies in the lower positive definite filtration and is orthogonal to it. Coordinate multiplication therefore has no same-layer component. Moving a coordinate across the pairing eliminates all components below $d-1$. Constructing the layer of degree $d+1$ by subtraction needs positivity only through $d$.

In the coordinates of the note, raising by $y,x$ drops the last and first entries, respectively. If the preceding layer has coordinate embedding $S$ and metric $G$, the lowering maps to that layer are $G^{-1}S^{\mathsf T} A_{k+1}^{\mathsf T}W_k$ and $G^{-1}S^{\mathsf T} D_{k+1}^{\mathsf T}W_k$. Thus the lower contribution to $T((yu)(xv)-(xu)(yv))$ contains $S G^{-1} S^{\mathsf T}=J_{k+1}$, including the rectangular first step. The upper contribution is exactly $\Delta W_{k-1}$. Moving the lower contribution to the other side gives the sign and slice order in (1). The inverse of $\Delta$ is unique by the row recursion, since the first row is fixed and each subsequent row uses only known data. Equality of domain and codomain dimensions proves existence for every skew right-hand side. The argument computes the actual next Gram before any test on that Gram. It remains valid at a first failing step.

If every layer passes, multiplication by the two coordinates is a commuting self-adjoint pair in a positive definite space of dimension $n d_B$. For a joint eigenvector orthogonal to the constant, moving any polynomial in the two operators across the pairing shows that the eigenvector is orthogonal to every polynomial class. Thus it vanishes. This gives both one-dimensional joint eigenspaces and strictly positive weights. Conversely evaluation on $n d_B$ distinct common zeros is surjective by polynomial interpolation and therefore an isomorphism by dimension. A positive rule there agrees with $T$ on representatives through $r$, giving positivity on all quotient products. This converse makes no assertion for fewer nodes or for a rule supported only on $q=0$.

## 4. Initial blocks and boundary

Testing the square ratio on $D_n(x)$ gives $z\ge c_n+t$, so $a c_n,b c_n<1$. The endpoint kernels in a fixed parity give the stated successive differences $u_i(h)$ and the orthogonal polynomials $F_i$ with leading coefficients $l_i(h)$. Only $0\le i\le n$ is needed for the norms. For $h=a,b$, the defining formula for $F_{n+1}$ remains polynomial even when $1-bc_{n+1}=0$. In the monic product basis the corner form in a fixed parity is rank one. The squared dual length on lower degrees is $K$ in the notation of Section 4 of the note, so the positive lower Gram gives $1/(ab)-K>0$. Eliminating it leaves exactly the stated rank-one subtraction. Positive semidefiniteness forces $g\ge0$. Multiplication verifies both generalized inverse formulas, including $H_d D H_d=H_d$ when $g=0$. Scaling the leading coefficients as described in the note scales the degree $d$ inverse Gram by $4^{-d}$ for a fixed $h$. Both sides of (1) then scale by $4^{d+1}$.

The angular theorem excludes $|x|\ge1$ for every real $y$. At equal weights and odd $n$ exchange excludes $|y|\ge1$. Otherwise the derivative identity in Section 5 implies $F_{l+1}(b,y)\ge yF_l(b,y)$ for $y\ge1$ and $0\le l\le n$. The Legendre recurrence proves this by induction on $P_{l+1}(y)-yP_l(y)$ starting at zero. Hence $F_{n+1}(b,y)$ dominates both $y$ and $F_3(b,y)$ for even $n$. The coefficient $1-e$ is strictly positive and $|F_n(a,x)|<1$, giving strict separation. In the odd auxiliary case the final summand of the expansion contributes $r_m yF_n(b,y)$. Bounding the remaining summands below by $-r_i yF_n(b,y)/4$ gives the claimed factor $1-5\sum_{i<m}r_i/4>1/16$. I also reran `python3 -B wall.py` in `central`. It reproduced $587891845/799959888<3/4$ at $m=5$ as the maximum for $1\le m<100$. Parity treats the opposite side. Finally the simultaneous reflection average of any degree $(2n+1)$ polynomial has degree at most $2n$ and preserves nonnegativity.

## 5. Independent finite checks

[The checker](check.py) uses only the Python standard library. I ran it with Python 3.13.5 and assertions enabled.

~~~sh
python3 -B check.py
~~~

Expect twelve lines beginning with `PASS`. The script uses rational polynomial arithmetic at a bracketed root of an explicitly supplied polynomial in $w=z/t$. An initial sign change ensures existence. Every inverse is checked by multiplication and each positive pivot by a rational bound on the final interval. The proposed root is validated by the original null equations and positive pivots on a complement of the kernel. This avoids any reliance on root approximations, irreducibility or a claimed eigenvalue ordering.

The script constructs $q$ directly from the residual monomial Gram and the univariate factors of $B$ by solving orthogonality equations. It imposes the ideal relations to extend the moments one degree at a time up to $2r$, checking even the unused equations. It compares the analytic initial matrices to direct Schur complements. For each new degree it compares the recurrence to a direct Schur complement in a rectangular monomial basis. Invertible restrictions of $R_k$ verify that basis in each tested degree. Positive pivots certify strict positivity up to each reported stopping point.

* The ten pairs $2\le n\le6$, $t\in\lbrace 1/2,1\rbrace$ passed all layers. For even $n$ the tested $e$ values are $0$ at $n=2$, $t/8$ at $n=4$, and $0,1/24$ at $(n,t)=(6,1),(6,1/2)$ respectively.
* For $n=4,t=1,e=1/2$, the form is positive through degree 5. The final diagonal entry of $W_1$ in degree 6 is below $-1/400000$.
* For $n=6,t=1,e=4/9$, the form is positive through degree 8, including the first two newly computed layers. The final diagonal entry of $W_2$ in degree 9 is below $-1/50000000$.

Both negative bounds use $h_{n-1}=1$. They disprove the proposed shortcut of checking just two new layers for arbitrary permitted auxiliary choices. At each of those same $(n,t)$ the checker verifies a different choice that passes.

## 6. Clarifications and remaining scope

The reviewed revision distinguishes $T$ from unrestricted $L$, specifies the extra rank check at $d_B=n$, limits the norm formula to the safe degree range, and gives a rational choice of $h$. These address my initial concerns. The bound on matrix order applies to the positivity tests. Computing the signed minors for $h$ can involve larger matrices. For a standalone presentation, display the source normalization and the value $1/((1+|\theta|)z)$, and describe the residual form as positive semidefinite before taking the quotient. The odd equal-weight construction fixes $B$ by exchange. There is no free auxiliary parameter in that case. Uniform positivity and a rule for choosing the even auxiliary parameter for all weights remain outside Proposition 1.
