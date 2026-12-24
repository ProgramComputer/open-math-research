# Independent review of the residual cover with private ports

24 December 2026. Agent-assisted mathematical review. I reviewed the proposed argument and its successive refinements before the final manuscript. I did not develop them. I checked the graph argument on paper against the source definitions. I separately rebuilt the Lean arithmetic lemmas as described at the end.

**Verdict.** The strengthened inequality

$$
\tau+p\le 3(a+m)+2J+u+4C
$$

holds for a face-score maximizer with the stated greedy grouping. The $12C$, $8C$, $6C$ and $5C$ variants also work. This is a partial theorem toward [Tuza's conjecture, abstract](https://link.springer.com/article/10.1007/BF01787705#Abs1). It does not establish $\tau\le 2\nu$. The first part of this report concerns the residual inequality alone. An addendum below checks the integrated manuscript.

I used [Nguyen Minh Vuong, v1, Lemma 4.2 on p. 11 and Proposition 5.1 on p. 13](https://arxiv.org/pdf/2612.12882v1#page=11) and [AaKanrui's Lean sources at dafa2cb67fde0e1308f706c8b42c87e2c7840f61](https://github.com/AaKanrui/math/tree/dafa2cb67fde0e1308f706c8b42c87e2c7840f61/Tuza/TuzaLean). In the latter I checked the roles of the definitions and results in `Optimal`, `LinkStats`, `HingeFamily`, `PrivatePage`, `TetraFamily`, `RootGeometry`, `RootOccupancy`, `Coupling`, `FaceAverage` and `ScoreOptimal`.

## Fixed configuration and admissible replacements

Fix $O,A,P$ maximizing $(k,a,p,m)$ lexicographically and then the score $S=2v+2c_u+3c_3$ over the remaining choices of $P$ with $O,A$ fixed. Here $u$ counts paired roots meeting a source, and $v$ counts private links. Let $J$ count the distinct hinges of the private singleton sources, and $2C=S-4J$. Choose one such owner per hinge. The singleton pages have disjoint side sets. The $J$ tetrahedra therefore have disjoint six-edge domains, which also avoid every retained triangle after deletion of their owners. This is precisely the construction in `TetraFamily.of_hinges`.

Take the edges of $A$, blue edges of $P$, two free sides of every chosen owner and all link bases, at cost at most $3(a+m)-p+2J+u$ by `Boundary.links_card`. The proof of Vuong's Proposition 5.1 leaves only free pages after the first two purchases. Each selected block owner has just one, already hit. A missed page from a different source has a selected red base, distinct from every block base and from every unselected hinge. Its free sides avoid the occupied gates and the purchased sides. Thus it is an eligible page, meaning a free page of a nonlink source outside the blocks that avoids all block domains.

Any edge-disjoint subfamily of eligible pages has distinct bases and sources. For every subset of this subfamily, replace the corresponding sources by their pages. The new sides avoid the original packing. The retained part still avoids the block domains. Every choice of one face per block gives a packing with the same four optimal counts. The score of each resulting configuration is at most $S$ by `ScoreOptimal.best`. No assumption about the new grouping or its hinge count is necessary.

## Excess available for any fixed set of replacements

For each root let $i$ count its block ports and $B$ count its edges occupied outside the blocks after the chosen subset of replacements. Each port is one edge of the root inside a block. The bounds $1\le B\le 3-i$ hold by `TetraFamily.root_fixed` and `port_room`. Indeed each block meets the all-blue root in at most one edge, so faces can avoid the root simultaneously. An unoccupied root could be added to the residual packing.

For an unpaired root let the excess $E$ be $2,0,3$ for $i=0$ and $B=1,2,3$ respectively, or $0,1/2$ for $i=1$ and $B=1,2$ respectively. Elsewhere put $E=0$. These are the complementary costs minus $i$ in the indicated unpaired cases in `RootData.cost`. On paired roots the two costs sum to at least $i$. On unpaired two-port roots they sum to $5/2$ if good and at least zero otherwise. The coupling in `RootData.exists_average` has at most one fifth of the latter roots bad. Consequently the two-port roots together pay their full incidence count. There are $4J$ incidences. In each outcome `TetraFamily.score_lower` bounds the cost sum by half the outcome's score, at most $S/2$. Hence for **every** admissible subset,

$$
\sum_R E_R\le S-4J=2C.
$$

The coupling may depend on the subset. Only the original $S$ and the fixed blocks enter the bound.

## Saturated roots and the one-edge purchase

Use the original $B$ to select all unpaired roots with $B+i=3$ and $i\le1$. At each such root consider all nonlink sources outside the blocks with a gate on this root and at least one eligible page. Every eligible page avoids this root, since its edges are occupied or in block domains. Remove all these sources from consideration before selecting a maximal family later. As a result every selected root retains its $B$ in all later subsets. This exclusion must include every incident eligible source, even when a side has already covered its pages.

For $(i,B)=(0,3)$ buy at most three bases for $E=3$. For $(1,2)$ buy at most one edge for $E=1/2$. A single source needs only its base. If there are two, every pair of their eligible pages must intersect in an edge. Otherwise both could replace their sources and leave $B=0$. Each source meets the root in exactly one gate because its base is red. Each apex lies outside the root, since otherwise the side joining it to the gate tail would meet the root in an edge. Thus Vuong's Lemma 4.2 applies with this all-blue root as the triangle. If the gates have a common tail the two apices must agree. For a common head each apex must be the other source's off-root base endpoint. The oriented gates fix which case can occur. Holding one page fixed and varying the other proves uniqueness in both families. Their common side covers both. One must allow the common-head case here.

Summing over the selected roots, even with duplicated purchases, costs at most twice their excess.

## Remaining switches

Choose an inclusion-maximal edge-disjoint family $F$ of eligible pages from the remaining sources and buy all their edges. Every missed page would meet some member by maximality. This costs at most $3|F|$.

For the replacement $abz\to abx$ the gates $az,bz$ are in distinct roots, since $ab$ is red. The root containing $az$ can receive only $ax$ from this page, and then it contains $zx$. Likewise the root containing $bz$ could receive $bx$ only if it contains $zx$. Distinct roots cannot both contain $zx$. Designate one gate root receiving no side from this replacement. It is unpaired. Flipping this switch alone drops its $B$ by one, so initially $B\ge2$. The saturated-root exclusion leaves only $(i,B)=(0,2)$. Two designations at the same root would give $B=0$ on flipping just those switches. Thus all designated roots are distinct and disjoint from the selected saturated roots.

Write $X=1$ for a replacement made. At its designated root, the switch contributes $-X$ to the change in $B$. Every other switch has coefficient in $\lbrace -1,0,1\rbrace$ because the root contains at most one of its gates and at most one of its page sides. The coefficients add since the replacements have disjoint sources and pages and the new sides avoid the original packing. A second negative coefficient would allow $B=0$ on flipping just that pair. Two positive coefficients would allow $B=4$ on flipping just those two. Hence exactly one of the formulas $B=2-X$ or $B=2-X+Y$ applies, with $Y$ a different switch.

Use one vertex per switch, with an arrow $X\to Y$ in the second case. In a finite weak component, iterating successors reaches a sink or a directed cycle. Adjacent vertices reach the same terminal object, so there is just one per component. This allows a directed cycle of length two but excludes loops. In a sink component set the sink to one and alternate by distance. Each vertex then earns at least two excess units. In a cycle component alternate on the cycle except for one equal pair if its length is odd. Then alternate on every incoming tree. Complement all bits in the component to get a second assignment. Each unequal directed pair earns two in one assignment and three in the other. An equal pair earns zero twice. For $n$ vertices the better assignment therefore earns at least $5n/2$ for an even cycle and $5(n-1)/2\ge5n/3$ for an odd cycle, where $n\ge3$ in the latter case.

The componentwise choices are jointly admissible. They ensure $3|F|\le(9/5)\sum_{R\ \mathrm{designated}} E_R$. The previous purchases cost at most twice the sum of the excesses at the selected saturated roots. These sets of roots are disjoint. Applying the excess bound to this one subset proves the claimed $4C$.

## Checks of the intermediate bounds

With all incident bases purchased at the saturated roots their cost is at most $4E$ per such root. For one remaining designation, condition on the other switches. Independent fair choices yield mean excess at least one, since the two values of $B$ are either $1,2$ or $2,3$. This proves $8C$. Using the one-edge purchase gives $6C$. Replacing the source with probability $3/5$ increases the conditional mean to $6/5$ in both cases, giving $5C$.

For the original $12C$ version choose the maximal family before any saturated-root purchases. At a designated root with $m_R$ designations, fix the other switches. Then $B=B_0+$ the number of unchanged designated switches, with $B_0\ge1$ and $B_0+m_R\le3-i$. These inequalities hold even for choices assigned zero probability. Freeze the one-port designations unchanged. Each such root has one designation and earns $1/2$. Flip the others independently and fairly. A zero-port root with one designation earns at least one in expectation, and with two earns $5/4$. No two-port designation is possible. Thus the expected excess is at least $|F|/2$, proving $3|F|\le12C$.

## Addendum on the integrated manuscript

I subsequently read the anonymous manuscript *A saving in every nonsingleton group of a triangle cover*, dated 24 December 2026. The SHA-256 digest of the reviewed TeX source is `9499cae4682a9e7cdfb656cbae506ebfc27587fc53025e024ff8ba331b6cc281`.

**Verdict.** The displayed bound with $R=913\nu(G)-344\tau(G)$, namely $R\ge0$ and $345(5R)^2\ge128^2(3\nu(G)-\tau(G))$, follows with the cited inputs for finite simple graphs. I found no substantive gap. This is a review of the mathematical proof. It relies on the stated earlier results and does not replace independent formal verification.

### Hypotheses and selector

I compared the common configuration with `Final.lean`, `FaceStats.lean`, `SingleMarks.lean`, `GroupedState.lean`, `MatchedSwap.lean`, `ResidualBounds.lean` and `PageCover.lean`. All counts can be taken on this one triple and grouping. In particular the four-coordinate maximization is over triples, the extra score comparison only needs fixed $O,A$, and $J$ counts distinct edges. The exactness of the subtraction defining $\sigma$ is supplied by `FaceStats.sigma_lower`. Both schedules use the same $x$. The residual and page estimates give nonnegative $r,d$, and the site count is at most $r$.

The two contact types agree with [Vuong, Lemma 4.3, pp. 11–12](https://arxiv.org/pdf/2612.12882v1#page=11). I checked the earlier two-page saving and constant-coloring credit against [Xidan Song, v1, equation (5) and §3.2](https://hexagonmath.org/pdf/2612.00916v1#page=2). Earliest assignment leaves all partners present. For the gate opposite the center there are at most $q-1$ distinct remaining partners and the conditional tests use distinct heads. The contact graph through the center has no triangle because the three heads would make a red triangle. For $q\ge5$ a triple supporting at most one contact follows by the complement argument. The group charges including nine for the center are at most $15$ for $q=2$, $8q-3/2$ for $q=3,4$, and $8q-1$ thereafter. A shared singleton hinge uses one equality test, regardless of the number of owners.

### Multiplicity, moment and arithmetic

I checked `InitialRules.lean`, `ProtectionBudget.lean`, `BoundaryRules.lean` and `Coloring.lean`. The fixed shell is a set, so it contributes one test per distinct edge. Its budget plus the unmarked spine budget holds before combining the selections. The boundary constructions charge the sums of their single tests by position, external edge, old position and charged source or site. Thus explicitly counting tests with multiplicity across these lists is valid. Both lists cover pointwise, and the shell alone contributes at least $3k$ at the constant coloring. Each test depends on the binary colors of at most five vertices. In particular the shared singleton rule and the large-group rules avoid tests with unbounded support.

Reversal symmetry restricts the Fourier expansion to sizes $0,2,4$, and multiplying by $16$ clears all pattern denominators. The triple sum can be indexed by three disjoint pairwise intersections. Each matrix norm counts the number of ordered splits of its union. The three zero-on-intersection conditions enforce all disjointness in the matrix contraction. Summing the squared factors over ordered sizes gives $345$. Nonnegativity of $X$ allows Cauchy–Schwarz on $X^{1/2}$ and $X^{3/2}$, giving $\mathbb E X^2\le345(\mathbb E X)^2$. Integrality bounds the second moment from below by the value at the constant coloring.

I independently substituted the definitions into both coloring budgets, the three linear identities and the expression for $z_{\ast}$. Exact rational arithmetic on each of the 15 coordinate unit vectors gave zero residuals. I also checked the illustrative tuple with $h=0$, $y=\ell=336$, $b=J=x+11=104$, $c_p=93$, $c_3=46$, $v=0$, which gives $N=-35$. This tuple concerns the earlier linear inequalities only. The moment argument gives each of $g-z_{\ast}$ and $L-z_{\ast}$ a lower bound of $2\sqrt{(3k-t)/345}$. Their coefficients $25,103$ in $10R$ give $5R\ge128\sqrt{(3k-t)/345}$. All other terms have nonnegative coefficients and signs.

### Exposition and coverage

Section 6 correctly separates the illustrative numerical tuple, the fixed blocks, the arbitrary replacement subset and the final choice of the bits. Its one-port purchase allows the common-head alternative. Its directed graph argument explicitly includes two-cycles. The residual cost and the final identity are consistent with the preceding sections.

Two minor clarifications would improve readability. In Section 2 specify that the first contact has exactly one gate **in total**. In Section 5 state the stronger lower bound on $L-z_{\ast}$ before passing to $L$, since the final theorem uses that stronger form. Both meanings are recoverable from the cited lemma and displayed formulas. The subsequent source revision clarified the first contact type and the use of original occupancies. The final proof explicitly returns to the stronger form of the second budget, so the second suggestion is optional.

### Lean statement and independent arithmetic rebuild

I inspected `TuzaUniform.fromSwitches` in `UniformBound.lean`, SHA-256 `8e52189eb0dbf9730d7c5a36dcd0e356b509ef79c362d1a21a6e3ee08dd1a33c`. With Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`, on arm64 macOS, I ran `bash verify.sh` in a fresh copy of the package’s Lean directory. The module imports only `Init`. Compilation with warnings as errors and the axiom audit passed. All six declarations reported only `propext`, `Classical.choice` and `Quot.sound`.

The intermediate `fromCounts` proves $81t\le215k$ from count hypotheses. The final `fromSwitches` assumes nonnegative integer counts. The groups equality follows by adding the definitions of $r,d$ and using $z=z_{\ast}=y-\ell$. The occupancy equation counts blue edges by roots, the score equation uses `cTwice` $=2C$, and the residual equation uses twice that variable, exactly $4C$. The other hypotheses translate the displayed definitions and inequalities without natural-number truncation. Choosing $f_1=g-z_{\ast}$ and $f_2=L-z_{\ast}$ satisfies the final two inequalities. The conclusion proves $344t\le913k$ and retains $25f_1+103f_2$ on the left when scaled by ten. This is partial Lean coverage. The new graph estimates, including the replacement lemma, and the moment lower bounds on the savings remain on paper.
