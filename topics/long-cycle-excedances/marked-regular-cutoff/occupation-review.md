# Independent check of the unsplit exponential-bin bound

An independent agent checked the unsplit exponential estimate preserved in
[the exact checker](occupancy_certificate.py) against the literal determinant in
`finite_determinant_parts` and `original_angular_window_limit`.
The checked numerical claim is for the determinant at adjacent sizes
$n,n+1$ and the same cutoff. The root transfer is a separate obligation.

The value factor follows from $w_a\sin(\alpha+\theta)-\sin\alpha
=S[\cos(\alpha+\theta)+ia\sin(\alpha+\theta)]$, and its normalized norm
is at most $kd_r|a|\rho_a^{r+1}$. The jump uses $s=r+1$ and has
normalized norm at most $k|b_s|\rho_a^s/S$. The old value cannot
have residual degree below $k$. A non-atom successor jump has $s>k$,
hence $r\ge k$.

Assign positive degree $s\ge k$ the bin $b=\lceil4s/k\rceil$.
It satisfies $s\le kb/4$ and $b\le5s/k$. For a product of occupied
factors, these inequalities add over every selected degree. A term of
total degree at most $n+1-k$ therefore has bin at most
$\lfloor5(X-1+1/K)\rfloor$ on $n\le Xk$ and $k\ge K$.
The non-atom bins up to degree $2k$ telescope through the reciprocal
piece of the original recurrence. The bin ending at $2k$ separately
includes $k|b_{2k}|<1/(4k)$. Above that point a bin contains at most
$k/4+1$ integer degrees, and all lie in the same factorial block.
These give the displayed per-bin mass caps.

For nonnegative bin polynomials $F_p$, the coefficientwise inequality
$\prod_{p\ne a}(1+F_p)\le\exp(\sum_{p\ne a}F_p)$ holds degree by degree.
For each subset of $h$ distinct factors, the orderings of that subset
occur $h!$ times in the corresponding power of the sum. The other
terms in that power are nonnegative. Repeated poles are permitted in
the upper bound after this comparison. The implemented coefficient
recurrence follows by differentiating the exponential. Its upward
rounding is valid because all entries in the recurrence are nonnegative.

In the jump at $s=k$, the fixed occupied degree is $n+1-k$.
A selected regular factor has degree $s_{\mathrm{mark}}>k$, and its degree
is determined after fixing the other degrees. If their bin is $b$,
then $s_{\mathrm{mark}}>\max(1,L-1-b/4)k$. Its absolute coefficient is
bounded at that single degree, after which the linear pole sum bounds
the possible marks. Expanding the other factors over all available
poles only increases their upper total mass. Terms with more than one
possible mark may be counted more than once. The complementary all-atom
terms require $hk=n+1-k$ and distinct pole labels, giving the
elementary-symmetric bound $(J_a/A)^h/h!$. Because
$h=n/k-1+1/k$, every possible $h$ lies between $\lfloor L\rfloor$
and $\lfloor X\rfloor$. In particular the endpoint $n=3k-1$ has
two cutoff factors and is included in the special bin with $L<3$.

The exact root-cycle recurrence independently gives
$d_{3k-1}=(1+\sum_{j=k}^{2k-1}1/j)/(3k-1)$, with an additional
strict positive lower bound $2kd_{3k-1}>1$. The same lower bound
with non-strict comparison holds throughout $2k\le n\le3k$ by
bounding the two-cycle harmonic sum below by
$(n-2k+1)/(n-k)$. For $n\ge3k$, the original probability theorem
gives the stated baseline $2kd_n>1.094$.

For the odd-pole tail, the kernel comparison and the telescoping
majorant give $2P^3W(P,g_0)$ even with the extra factor $|p|$.
The exponent $E$ is at least 3 throughout the tested ranges.
The retained distinguished poles include the omitted occupied factors
through the additive $T/2$ in the linear coefficient bound.
When the distinguished pole is itself omitted, all factor masses have
the independent uniform upper sum $(11/4)J_*/A$. The corresponding
complete product is at most $\exp((11/4)J_*/A)$, and the omitted
distinguished pole still carries its radial decay. Hence the bounds
survive the original-row limit.

The general helper should explicitly require $K\ge13$ or replace
the probability bound $61/100$ by 1 when $K<13$. In the checked
ranges, including the archived-range caller, $K\ge13$ holds. The
optional stronger load in those calls is justified by
$nS^2=(n/k)(kS)^2/k\ge L\,\mathrm{entrance}^2/K_{\max}$.
The repository checker enforces $K\ge13$.

The independent interpreter used binary outward rounding at resolution
$2^{-44}$ and evaluated the truncated exponential by separately
convolving each positive power instead of using the derivative
recurrence. It checked the original root-cycle recurrence and bin masses
at nine cutoffs. The floor at the special endpoint is 144510 millionths.
The minimum for $3\le n/k\le4$ is 164730 millionths. The minimum for
$4\le n/k\le18$ at $k\ge250$ is 80759 millionths. All 127 archived angular
slabs passed, with minimum independent floor 461996 millionths in
aspect $[7,8]$ and cutoff interval $[121,142]$. Each exceeds its
corresponding prototype floor. The separate interpreter is
[review_occupancy.py](review_occupancy.py).
