# Uniform pair demands with at least two marks

25 December 2026. Partial result toward [Tuza’s conjecture](https://doi.org/10.1007/BF01787705). See [Tuza’s triangle hypergraph formulation, Example 1, p. 706](https://korandi.org/docs/misc/setsgraphsnumbers/setsgraphsnumbers50.pdf#page=2), [sources and scope](sources.md) and [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343).

**Formal verification — ⬜ None.** ProgramComputer used OpenAI Codex for the proofs, exact calculations and independent agent-assisted reviews. The proofs are written mathematics. The general conjecture remains open.

## Theorem

In a finite simple graph $G$, fix a maximum packing of $k=\nu(G)$ edge-disjoint triangles. Let $\tau(G)$ be the minimum number of edges meeting every triangle. Use the [packing setup](README.md#setup). Delete the edges of **all** exceptional owners to obtain $R$. Choose $r$ exceptional owners of type 3, leaving $m$ other exceptional owners. A type 3 owner has a tip joined in $R$ to each of its three vertices.

* For a chosen owner $abc$ with tip $t$, mark position $ab$ if its opposite spoke $ct$ belongs to the packing, and similarly for the other two positions. Require at least two marks per chosen owner.
* A pair demand uses one edge of each of two chosen owners and a third edge in $R$. Count all these demands before choosing a cover. Require that at each participating owner all its pair demands use the same position. This is its preferred position.

For every such choice the cover number satisfies

$$
\tau(G)\le 2k+m.
$$

In particular, the factor two follows if $m=0$. Arbitrary spoke repetitions, three-owner demands, and four- and five-clique units are allowed. The result does not include arbitrary nonuniform participants or one-mark chosen owners.

## Proof roadmap

Repeated requests for one edge cost a single purchase. The difficulty arises when different edges of a packed face receive requests. The proof limits the pair degrees at such faces and then bounds the average cost of serving them.

1. The [unit lemma](../packing-units/units.md), [tip lemma](../packing-units/path.md) and [first pair exchange](../frontiers/transport/proof.md#first-exchange) place preferred spokes in four-cliques and identify their shared opposite edges. The [localization lemma](../labels/localization/localization.md#all-tips-equal) excludes three-owner triangles with equal tips.
2. The [two-demand exchange](two-units.md) bounds the pair degree of each owner at competing preferred spokes by two. The [orientation theorem](oriented.md) shows that when all three spokes are preferred, one of them serves only degree-one owners.
3. The [cut argument](uniform.md#3-requests-and-two-kinds-of-omissions) buys uncut positions to meet all three-owner demands. It omits some preferred positions while protecting every pair demand. The [joint selection estimate](uniform.md#6-joint-selections-at-two-neighboring-owners) accounts for duplicate purchases. The [final calculation](oriented.md#7-consequence-for-all-uniform-pairs-with-two-marks) modifies the original cancellation and degree estimates to cover arbitrary units.

The supporting exchanges use $r,k$ as vertex names locally. In the cover they again denote the numbers of chosen owners and packed triangles.

## Review record

The [earlier degree estimate](heavy.md) supplies the geometric setup and the opposite-pair cover. The [four-clique argument](three.md), [five-clique alternatives](eight.md#1-the-same-exchange-with-flexible-units) and [unequal-tip switch](single.md) supply the local changes. See the reviews of [the initial bound](heavy-review.md), [clique calculations](eight-review.md), [unequal tips](single-review.md), [two demands](two-units-review.md), [the original cut estimate](uniform-review.md) and [the final result](oriented-review.md). Draft hashes in those reports identify the versions reviewed before corrections and editing. The reports record the corrections made in the linked texts.

## Reproduction

Use Bash, diff and Python 3.10 or later with assertions enabled. Only the Python standard library is needed. From this directory run

~~~sh
bash uniform-check.sh
~~~

Expect one line reading **PASS uniform cover**. The [suite](uniform-check.sh) compares all seven programs with their logs. The [final checker](oriented-check.py) uses exact fractions. The [independent count](oriented-review.py) retains 98,464 ordered arrays and reproduces all nine minima. The negative entries in the [earlier comparison](two-units-review.log) measure the failure of a simpler allocation. The final calculation passes. The programs check local cases and arithmetic. The geometry and probability arguments are on paper.
