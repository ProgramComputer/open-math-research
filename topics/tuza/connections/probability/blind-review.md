# Independent blind review of the fractional matching bound

Agent-assisted mathematical and computational review, 24 December 2026.

**Verdict.** I find the stated rounding theorem correct for every finite 3-uniform hypergraph with a feasible nonnegative fractional matching whose positive support has incidence girth at least 540. The argument proves

$$
\nu(H)\ge (3/4+10^{-14})\sum_e x_e.
$$

There is no uniform degree restriction. I found no substantive gap. I recommend minor clarifications below. I assume no Lean or Rocq verification. The Python computation checks scalar estimates and examples. The probabilistic argument and the transfer to graphs are mathematical proofs on paper.

**Scope.** This is a partial result toward Tuza's conjecture. It does **not** settle the full conjecture. The [published abstract of Zsolt Tuza, *A conjecture on triangles of graphs*, Graphs and Combinatorics 6 (1990), 373–380](https://link.springer.com/article/10.1007/BF01787705) asks for a cover of at most $2k$ edges whenever the graph has at most $k$ pairwise edge-disjoint triangles. Taking $k=\nu(G)$ gives the original inequality. No girth, decomposition or fractional cover condition appears in that question.

## From the hypergraph to the graph

In the triangle hypergraph, disjointness is exactly edge-disjointness. Zero-weight triangles may be discarded for the packing lower bound. The cover must still hit all triangles. If every one of the $m\gt 0$ graph edges on triangles has load one, summing loads gives $3\sum x_e=m$, hence $\nu(G)\gt m/4$. A uniform random two-coloring leaves $m/2$ of those edges monochromatic in expectation. Every triangle has a monochromatic edge. This proves $\tau(G)\lt 2\nu(G)$ under the stated decomposition and girth assumptions. When $m=0$ both parameters vanish.

More generally, a cover bound $\tau(G)\le(3/2)\sum x_e$ suffices together with the support hypothesis. If an optimal fractional cover weights each active graph edge below $1/2$, a zero among those weights would violate a triangle constraint. Complementary slackness then forces saturation by any optimal packing. This argument supplies no girth guarantee. The two small complete graphs in the argument illustrate why the unrestricted rounding estimate would fail even for triangle hypergraphs.

Private padding preserves the conflict relation and creates no cycles. In the cubic example, every reduced color word of length below $g$ moves the root in the finite tree ball. This excludes short cycles in the Cayley graph. The subdivision and bridge construction preserves the girth lower bound and supplies an odd cycle if necessary. A perfect matching of the star hypergraph would select exactly one endpoint of every graph edge, giving the impossible bipartition. The example is correctly limited to the hypergraph setting.

## Rates and numerical certificate

Write $u=x+h$ and $v=x-2h$. For the full-load model, $s=-\log(1-t)$ splits the clock integral into intervals of length $L=\log 2$. The resulting mass is $B(u)+E(u)B(v)$. At $h=0$ it equals one at $x=1/3,1/2$ and exceeds one at $x=2/5$. Differentiating at those first two points gives

$$
C=\frac{6-8L}{6-4L},\qquad
D=\frac{8-12L}{24\sqrt{2}-40+6L}.
$$

I obtain switch points near $0.13778684$ and $0.42378426$. The branches used by the certificate cover both switches. At $0.7$ the third branch still applies. The change to $h=0$ above that point causes no problem because the estimates are pointwise in $x$.

The inequalities $-x/5\le h\le 0.141x$ imply the rate bounds on $[0,0.7]$, including $u\lt 0.8$ there. For a partition of unity with all parts at most $0.7$, let $b$ be the total on the first branch and $r$ count the other parts. Their sum of perturbations is at most $C(1-b-r/3)$ for $r\ge3$ or $D(r/2-1+b)$ for $r\le2$. Adding $-b/5$ suffices in either case. If a part exceeds $0.7$, the rest are smaller than $1/3$. Completing a subpartition with sufficiently small parts of total weight $1-S_v$ removes at least $0.8t(1-S_v)$ from its completed cumulative load. This gives the required load bound for all times.

I ran `python3 verify.py` with assertions enabled on Python 3.13.5. It passed. I checked the interval operations, nonzero divisors, the geometric bound on the tail for $\log 2$, and the Taylor remainder with $e^{3/2}\lt 5$. The three integrated moments give $B,B',B''$ with the stated factors of $L$. The code differentiates $B(u)+E(u)B(v)$ twice along each affine branch and encloses the exact slopes. The two concavity checks and stationary values of one bound the middle branches. The outer intervals are checked directly. The printed slopes are lower endpoints of enclosures.

For an independent arithmetic check, I integrated directly over rectangles with $x$-width $1/200$ and $s$-width $1/192$ on $0\le s\le1$. The two integrands were

$$
Lu\exp(L(2-3u)s),\qquad
Lv\exp(L(2-3u)+L(2-3v)s).
$$

For a term $Lw\exp(p)$ its second derivative along an affine branch is $L\exp(p)b(wb-2w')$, with $b=-p'$. I used outward-rounded integer arithmetic at scale $10^{28}$. For $L$ I summed $1/(k2^k)$ through $k=96$ with tail bounded by $1/(97\cdot2^{96})$. I enclosed $\sqrt2$ by integer square root and bounded $\exp(p)$ between $(1+p/N)^N$ and $(1-p/N)^{-N}$ with $N=2^{22}$. This gave the following conservative upper bounds.

| Range | Branch | Quantity | Upper bound |
|---|---|---|---|
| $[0.13,0.43]$ | $C(x-1/3)$ | Second derivative | $-2.33$ |
| $[0.42,0.7]$ | $D(1/2-x)$ | Second derivative | $-0.80$ |
| $[0,0.14]$ | $-x/5$ | Mass | $0.893$ |
| $[0.7,1]$ | $0$ | Mass | $0.913$ |

I also enumerated all candidate packing and cover subsets in the four small examples. In the order of the checker, the pairs $(\nu,\tau)$ are $(1,2),(2,4),(4,6),(4,4)$.

## Existence of the clock distributions

Along the interpolation, each incident load derivative is at least $a_e$, since the original derivative includes $a_e$ and the other endpoint derivative is one. In $W_v'$ the term $-a_e A_v$ cancels the contribution from $M'$. Hence $W_v\ge1$. Differentiating the integral of $f$ in the interpolation parameter produces a direct term from the factors $A_v$ and an integral from the exponential. Reversing the order in the latter gives the factor $-[M(T)-M(t)]$ inside the integral. This is exactly the asserted $W_v(t)-M(T)$ identity. The denominators stay at least $1/4$, so the differentiation is justified. The integrating factor makes $M(T)-1$ times a positive factor nondecreasing. Its final value is nonpositive, giving $M(T)\le1$ and then monotonicity of $M(T)$.

For a slack vertex and central weight, $W_v'\ge(1/8)\cdot2\cdot0.1$ until $1/2$ when $\lambda\ge1/2$. Thus $W_v-1\ge1/80$ thereafter. The integrated mass difference is at least $(1/2)(1/4)(0.07)(0.08)/80=8.75\cdot10^{-6}$. This suffices for the added exceptional density. The outer weight ranges already have slack greater than $0.02$.

## Tree process and finite comparison

At a vertex, deleting the parent triple leaves independent incoming branches. A triple offers to its parent vertex if it arrives while its two child vertices are free in their branches. Multiplying the proposed incoming messages gives $1-R_v$ by integration of the logarithmic derivative. Removing one factor gives the required free probability $q_{ve}$. Substituting into the integral equation for offers gives $-p_{ve}'$ and using all three vertices gives density $a_e$. The uniqueness estimate follows by telescoping differences of products of numbers in $[0,1]$. The maximum degree of each fixed finite input suffices for this step. At $T$ every free branch has probability at least $1/4$. The extra interval decreases this by at most $10^{-7}$ by the incident weight bound, so its three-branch acceptance factor exceeds $0.24^3\gt 1/100$.

The path argument is uniform in the input degree. Only paths of **arriving** triples can transmit a dependency. The integrated envelope is $10.5+10^{-7}\lt 11$. For a prescribed sequence of $k$ distinct triples, the ordered integral is at most $11^k/k!$ times the product of weights. Summing each next weight costs at most three. This yields $11\cdot33^{127}/128!\lt 2.03\cdot10^{-22}$ times the first weight for $k=128$. The bounds tend to zero with $k$. Local finiteness and countably many possible starting triples give a well-defined process almost surely on the covering tree.

A sequence of 128 triples starting at a triple uses incidence radius at most 254. Starting at a vertex instead costs at most 255. The four outside vertices are at distance three from the center, so the needed prefixes fit within radius 258. The proposed radii 260 and 264 suffice because $2\cdot264+1\lt 540$. Under the common clocks, the event of an initial decreasing sequence of length 128 is identical in the two balls. Without such a sequence, all recursive queries terminate inside the coupled region. This explains why a single tail bound suffices per query. Deletions preserve this reasoning when clocks on survivors keep their original laws. Removing the triples that meet the center leaves the four separate child branches in the coupled ball. Independence is needed only in the covering tree. A union bound transfers their joint event with loss at most $4\cdot10^{-20}$.

## Local improvements and final margin

The choice mass at each specified vertex exceeds $0.1$. Incidence cycles of lengths four and six are excluded, ensuring that the two replacements are distinct and disjoint. For $t\le\delta$, the density is between $0.7x_e(1-t)^3$ and $1.4x_e(1-t)^{-3}$, which implies the proposed early bounds. Requiring all neighbors absent through $\delta$ costs at most $6\delta$ in probability. The remaining clocks are independent of this event, and accepting the center disables all deleted neighbors. Thus the probability of an available replacement exceeds $1.9\cdot10^{-5}\delta x_e$.

For any given vertex, summing early proposal probabilities gives at most $2\delta(1+3+3)$. The first term counts centers and each of the other terms counts a chosen slot by summing over the chosen triple first. Conditioning only on the center's choices and early clock preserves independence of other centers' proposal data. No conditioning on full success is needed. The collision deduction is at most $196\delta^2x_e$. The resulting disjoint replacements do not disturb other matched triples. The gain coefficient after the conservative tree deduction is at least

$$
1.9\cdot10^{-5}\delta-196\delta^2-10^{-20}\gt 1.8\cdot10^{-14}.
$$

Exceptional triples instead gain at least $10^{-9}-10^{-20}$ per unit weight beyond $3/4$. Linearity of expectation and the maximum matching bound give the claimed conclusion, including the vacuous zero-weight case.

## Readability

The sections follow a workable proof order. I recommend defining an offer before introducing its no-offer probability and saying explicitly that the construction raises the baseline by two different mechanisms, spare clock mass and disjoint exchanges. Specify finite arrivals in dependency paths so a clock that never rings cannot count as the first step. Say that neighbors must be absent through $\delta$ to make the product estimate immediate. The radius calculation above would also help readers distinguish independence on the covering tree from approximate agreement in the finite graph. These clarifications do not require a change of constants.

## Editorial follow-up

The [matching argument](README.md) now defines an offer, distinguishes the two gains, specifies finite arrivals and absence of neighboring arrivals through $\delta$, and counts the incidence steps in each coupling. The [scalar checker](verify.py) is unchanged. The [companion cover arguments](extension.md) have a [separate review](cover-review.md).

The [rectangle computation](rectangles.py) was reconstructed from the description above after review. Run `python3 rectangles.py` with Python 3.10 or newer and assertions enabled. The four outward-rounded upper bounds must satisfy the displayed table.
