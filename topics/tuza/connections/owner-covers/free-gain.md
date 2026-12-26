# Extra payments saved by choosing the leg cut

26 December 2026 UTC. Additional partial result for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343) using [the two-page theorem](multiple.md). No formal verification.

A leg can sometimes be made to cross the cut more often than half the time. To use this gain we must keep the distribution of the bits used in the type 3 argument. For instance, conditioning on a cut edge with two core endpoints could destroy independence in a request count.

Use the [setup of the two-page theorem](multiple.md#statement-and-strategy), with $a$ chosen type 2 owners and $m$ unchosen exceptional owners. Let $F$ be the simple graph on the original vertices with exactly the $2a$ chosen legs for edges. Call a vertex free if it lies on no chosen **core** owner, meaning a chosen type 3 owner with two or three marked positions. The restriction refers to the three vertices of the packed triangle. The tip alone does not prevent freedom.

## A local improvement

**Proposition 1.** Take any independent set $I$ in $F$ of free vertices of positive degree. With $d_v$ the degree in $F$, set

$$
W(I)=\sum_{v\in I}\frac{d_v}{2^{d_v}}\binom{d_v-1}{\lfloor(d_v-1)/2\rfloor}.
$$

Then

$$
\tau(G)\le 2k+m-W(I).
$$

The inequality is strict if at least one type 3 owner is chosen. In particular $m<W(I)+1$ suffices for Tuza, and in the strict case even equality suffices.

**Proof.** Give every vertex outside $I$ an independent fair bit. The [type 3 construction](all-type-three.md) still has the same distribution. It makes all choices at one-mark owners deterministically. The bits used in the core construction occur only on core triangles. This includes the bits inspected at neighbors when deciding whether to omit a purchase. The ranks and label coins are independent of these bits. For the type 3 calculation alone, extend the core bits by fresh fair independent bits elsewhere. This restores even the joint law on faces used to condition the calculation, without changing any purchases. See the [review](free-review.md). Thus the expected type 3 and unit accounting is unchanged, including any strict saving. The old cover treats all the $a$ additional owners as unchosen. We can now replace their three purchases by the base and the uncut legs exactly as in [the cover argument](multiple.md#5-the-cover). Coverage there holds for each assignment of bits. It does not require independence of the bits at the legs.

Each vertex $v$ in $I$ sees all its neighbors already colored. Choose its own bit to minimize its uncut incident edges. These decisions do not compete, since $I$ contains no leg. A leg outside the incident stars remains uncut with probability $1/2$. If $j$ out of $d=d_v$ neighbors have bit one, the number uncut at $v$ is $\min(j,d-j)$. The expected saving over $d/2$ is

$$
2^{-d}\sum_{0\le j<d/2}(d-2j)\binom dj
=\frac{d}{2^d}\binom{d-1}{\lfloor(d-1)/2\rfloor}.
$$

The first equality with the expected saving follows by symmetry of the binomial probabilities. The sum telescopes using $(d-2j)\binom dj=d(\binom{d-1}j-\binom{d-1}{j-1})$, taking the last binomial as zero at $j=0$. Different vertices of $I$ may share neighbors. Linearity of expectation suffices.

The bases and legs together therefore cost $2a-W(I)$ in expectation, replacing $3a$ out of the previous $2k+m+a$ allowance. This proves the bound, and integrality gives the last assertion. $\square$

For example, every free vertex of degree one or two contributes $1/2$, and every free vertex of degree three or four contributes $3/4$. In particular if no type 3 owner was chosen and $a>0$, a single free vertex already gives an integral saving of one.

## A second improvement

**Proposition 2.** Partition the vertices of $F$ into blocks, each containing at most one vertex that is not free. For each block $C$ choose a cut of the induced graph $F[C]$ crossing $b_C$ legs. The same bound and strictness hold with $W(I)$ replaced by

$$
W=\sum_C\left(b_C-\tfrac12|E(F[C])|\right).
$$

**Proof.** Choose the specified cut or its global bit reversal in each block with equal probability and independently between blocks. The bits on core vertices are still independent and fair. Every leg between different blocks is uncut with probability $1/2$, while each block crosses exactly the specified number. Now repeat the coverage and expectation argument of Proposition 1. $\square$

For a matching of $b$ legs with at least one free endpoint on each, take these pairs as blocks and all remaining vertices as singletons. This gives $W=b/2$. Alternatively take a component of $F$ containing at most one core vertex. If the component is bipartite, one can save half its number of edges in a single block. The two propositions give alternative choices of the same random cut. Their savings cannot simply be added for overlapping sets of legs.

## Exact checks

With Python 3.10 or later and assertions enabled, run `python3 -B free-gain.py` from this directory. The [test](free-gain.py) checks all neighbor bit strings through degree 18, all 12,625 choices of a graph on five labeled vertices and an independent set, and 16,640 single-edge tests of the block formula. Isolated vertices in a test set have zero gain. The [reference output](free-gain.log) is included in [the combined check](multiple-check.sh).
