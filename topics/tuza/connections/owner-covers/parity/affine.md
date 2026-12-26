# Coupling leg and owner purchases by binary parity equations

26 December 2026 UTC. [Reviewed](review.md) conditional result for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). No Lean or Rocq verification.

## Purpose

In [the type 3 theorem](../all-type-three.md), every uncut position of a core owner is bought. This lets us cover a triangle on three such positions. Other owners may have only two eligible positions in a triangle, or just one. A vertex cut need not pay any of them. We allow an affine function of the cut bits for each new purchase. We give an exact test within this class and a resulting cover bound. The test involves discrete choices before linear algebra. We do not claim a polynomial running time for the entire search.

## 1. Input and guarantees

Fix a maximum packing of size $k$ in a finite simple graph. Follow [the type 3 notation](../all-type-three.md#the-result) and [the residual page numbering](../../packing-units/interactions/expansion.md). A page here has two edges in the graph left after deleting all exceptional owner edges. The [pure type-one example](spine.md) uses the separate convention of counting packed edges directly.

Choose a family of exceptional owners as follows.

* Include any type 3 owners. Those with just one marked position buy that position and the opposite spoke. The others are called core owners. Write $C$ for the set of vertices of the core owner triangles.
* Include $a$ type 2 owners, each with pages on just one base. Buy each such base. Their $2a$ legs are adjustable.
* Include $b$ type 1 owners with no pages. Make all their $3b$ positions adjustable.
* Leave $m$ other exceptional owners unchosen and buy all their edges.

Let $D$ denote the set of $2a+3b$ adjustable positions. All positions here are actual edges of $G$.

First use the type 3 construction while treating the $a+b$ new owners as unchosen. Retain all its purchases except the three edges of each new owner. The type 2 bases are then bought as above. There is no requirement that a type 2 owner have an ordinary page.

For the test, list each graph triangle touching $D$, except those already hit by a type 2 base, an unchosen edge or a one-mark owner's fixed payment. On each listed triangle $T$ use only its **available positions** $P_T$, the adjustable positions and the core owner positions on that triangle. In particular this includes a test for each type 1 owner itself. Positions in a unit and unpaid positions of one-mark owners are excluded from $P_T$.

The core bit vector $Y$ consists of independent fair bits indexed by $C$. For a core position $uv$ put $q_{uv}=Y_u+Y_v$ over $\mathbb F_2$. We may rely on its purchase when $q_{uv}=0$. The core construction makes some additional purchases. We do not rely on those for the listed triangles.

An **affine choice** assigns an affine form $q_e$ to each $e\in D$ in the bits $Y$ and any finite number of auxiliary independent fair bits. Buy $e$ when $q_e=0$. We require that on every listed $T$ at least one form on $P_T$ be zero for every bit assignment. This is a pointwise requirement using the stipulated core guarantees.

## 2. The cost

**Proposition 1.** For an affine choice meeting the requirement, let $n_0,n_1$ be the counts of adjustable forms identically zero and identically one respectively. Then

$$
\tau(G)\le 2k+m+\frac{n_0-n_1-b}{2}.
$$

The inequality is strict if the chosen family includes a type 3 owner.

**Proof.** Sample the core construction with its original independent law, including ranks and prepayments. Use its vertex bits on $C$ and independent auxiliary bits for the new purchases. Every unlisted triangle is covered either by a retained purchase or by a fixed payment in the definition of the list. A listed triangle is covered by the pointwise requirement. This reasoning applies even when several triangles make different uses of the same leg. In particular each core position still has its original bits. There is no independence assumption on the new purchases.

The initial bound before replacing purchases on the $a+b$ owners is $2k+m+a+b$ in expectation, strict if there is any chosen type 3 owner, by [the proof of the type 3 theorem](../all-type-three.md#proof-of-theorem-1). If no type 3 owner was chosen, ordinary unit covers and all exceptional edges give the same nonstrict bound. The $3(a+b)$ purchases to be replaced are on distinct exceptional edges bought only at these owners. No spoke or unit payment used those edges. Pay $a$ bases and an expected

$$
n_0+\frac{2a+3b-n_0-n_1}{2}
$$

adjustable edges. This uses the fact that every nonconstant affine form is fair, as flipping any one input with nonzero coefficient reverses the value. Combining these costs gives the assertion. $\square$

For example, if $m=0$ and $n_0-n_1\le b$, this supplies a cover within $2k$. An individual adjustable position has purchase probability at most $1/2$ exactly when it is not identically zero. The [tree example](spine.md) explains why that stronger individual condition need not be attainable, even with no type 3 owners.

## 3. Replacing coverage by linear equations

**Lemma 2.** For a fixed family of affine forms, the pointwise requirement on $T$ holds if and only if some nonempty subset $S_T\subseteq P_T$ satisfies the identity

$$
\sum_{e\in S_T}q_e=1+|S_T|\pmod 2 .
$$

**Proof.** If the identity holds, all the selected forms cannot simultaneously equal one. Conversely, write $q_e(u)=d_eu+c_e$ with $u$ the vector of all input bits. Failure to have any assignment making every $q_e$ on $P_T$ equal one means that the equations $d_eu=1+c_e$ are inconsistent. Row reduction gives a sum of rows with zero left side and right side one. The indices used with nonzero coefficient give the required subset. $\square$

For a pair of positions a singleton subset requires that position to be paid permanently. The two-element subset forces opposite purchases. For a triple there is also a choice using all three positions, requiring the three forms to sum to zero.

## 4. An exact test

Choose one subset $S_T$ as in Lemma 2 per listed triangle. With $q=(q_e)_{e\in D}$, these identities have the form

$$
Aq=c+BY .
$$

The row of $A$ is the indicator of the adjustable positions selected on that triangle. The row of $B$ sums the endpoint vectors of the selected core positions modulo two. The constant is $1+|S_T|$ modulo two. We may also prescribe any disjoint sets of adjustable coordinates to be fixed to zero or one by adding rows with the given constant, one coefficient in $A$ and a zero row in $B$.

**Theorem 3.** The following test is exact for the affine choices and costs of Sections 1 and 2.

1. Try the subsets in Lemma 2 and the optional fixed coordinates described above. For each such system, require $c$ and every column of $B$ to lie in the column space of $A$.
2. For a passing system solve $Aq_0=c$ and $AQ=B$. Take a matrix $N$ whose columns form a basis of the nullspace of $A$, and use the affine choice

$$
q=q_0+QY+NZ
$$

with $Z$ a fresh vector of independent fair bits, one per column of $N$.
3. A coordinate with a nonzero row of $[Q\ N]$ is fair. Otherwise it is constant at the corresponding entry of $q_0$. Compute $n_0-n_1$ from those constants. The least value obtained equals the least possible among all affine choices meeting the pointwise requirement.

For the test that every individual adjustable marginal is at most $1/2$, omit the optional fixed rows and accept if a passing system has $n_0=0$.

**Proof.** If a system is feasible for all core assignments, take $Y=0$ and then each coordinate vector in turn. Subtraction gives the column test. Conversely the formula in Step 2 solves every row identically, including for every auxiliary assignment, so the pointwise requirement follows from Lemma 2.

Take any admissible affine choice, using any number of extra bits. Select identities provided by Lemma 2 and prescribe all its constant coordinates. The resulting system passes Step 1. For each fixed $Y$ the choice in Step 2 ranges over the entire solution space because $N$ spans the nullspace. Thus any coordinate constant in the new construction was constant in the original choice, and all original constants are preserved by the added rows. The objective is unchanged. Without prescribed constants, the same argument shows that Step 2 creates no new constant zeros. This suffices for the individual marginal test. $\square$

The exactness is limited to these requirements. A cover may exploit further payments from the type 3 strategy. A joint distribution may also use functions outside the affine class. Finally, a fixed integral choice is itself an affine choice. When $C$ is empty, the full cost search can therefore include finding an integral cover directly. The advantage of the column test is that a proposed set of parity equations can be checked in one linear system without enumerating cuts.

## 5. A coupled example

Use the second graph in [the one-page obstruction checks](../multiple-review/README.md#5-what-fails-with-only-one-ordinary-page). Its packing is $vbc,vaf,ftp,vtr$. In addition to the owner edges complete the cliques on $ftpq,vtrs$ and add $ab,ac,at$. The type 3 owner $vaf$ has tip $t$ and two marks. The other exceptional owner $vbc$ has one ordinary page on $bc$. A common vertex cut on the legs and the core positions can miss $vab$.

Buy $bc$. The only listed triangles are $vab,vac$, so the full available subsets give

$$
q_{vb}+Y_v+Y_a=1,\qquad q_{vc}+Y_v+Y_a=1.
$$

Take both leg forms equal to $1+Y_v+Y_a$. Whenever the hinge $va$ crosses, both legs are bought. When it does not cross, $va$ itself is bought. This works for every core assignment. Both leg forms are fair and the type 3 law is unchanged. Here $k=4$, $m=0$ and there are no type 1 owners, so $\tau(G)\le7$ by strictness and integrality. The separate exact check gives $\tau(G)=6$.

[Scope and sources](sources.md) · [Finite checks](check.py)
