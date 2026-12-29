# Preserving all dropped bases in the packing comparison

⬜ **None** for Lean or Rocq. This is an independently reviewed partial reduction for [Tuza's conjecture](https://github.com/ProgramComputer/open-math-research/issues/343).

[Theorem 1 and proof](paths.md) · [Independent mathematical review](review.md) · [Example checker](paths.py) · [Independent rank checker](audit.py)

Let $U$ be the neighbors of a new vertex $x$ added to $F$. Keep the three equal packing numbers $q$, the packing by triangles with two heads and the local exclusions in [the earlier head argument](../heads/README.md). For the precise hypotheses see [§1](paths.md#1-reduction-to-a-graph-on-the-heads). We construct a subgraph $H$ of $F[U]$ with

$$
2\tau(F+xU)\le4q+\tau(H)-2\nu(H).
$$

In particular a counterexample minimal by edge count cannot have this structure. There is no requirement on how the missed triangles are oriented or overlap. We have not removed the conditions on the initial packing and the local contacts.

The difficulty is that replacing a native triangle can consume a head edge needed for a later comparison. The new argument follows successive replacements as long as they release a useful leg. It separates the last provisional matching from the replacements used in the packing. This makes every dropped edge available at once, including all edges of a maximum packing in $H$.

## Minimum degree two in ordinary rows

[Theorem 1 and proof](degree.md) · [Independent review](paired-review/degree-review/review.md) · [Exact examples](degree.py) · [Independent checks](paired-review/degree-review/check.py)

Let $F$ be the old graph, $U$ its set of heads, $M$ a matching outside $U$, and $x$ a new vertex joined to $U$. Assume the triangle packing numbers of $F$, $F-M$ and $(F-M)+xU$ are all $q$. Fix a packing in $F-M$ of $q$ triangles each on two heads and one exterior vertex. In the row at head $a$, use one vertex for each leg $aR$ involved in an ordinary contact $aRS$, meaning $RS$ is an exterior edge outside $M$. Join the two legs of every such contact.

Suppose each packed triangle has at most one leg in these rows, and every vertex of every row has degree at least two. Then for some subgraph $J$ of $F[U]$,

$$
2\tau(F+xU)\le4q+\tau(J)-2\nu(J).
$$

In particular, if Tuza's inequality holds for smaller graphs then $F+xU$ needs at most $2q$ cover edges. This reduction needs neither distinct exterior labels across the rows nor a strict expansion condition. It does require the packing and one-leg hypotheses above. The [degree-one examples](paired-review/degree-review/weak.md) obstruct intermediate moves. They do not contradict the transfer.

### Proof sequence and verification

1. [Reversals](route.md) let certain requests change rows. An [exact obstruction](route-boundary.md) shows why choosing directions alone is insufficient. The [independent reconstruction](paired-review/route-review/review.md) checks the orientation constraints.
2. [Crown reduction](core.md) removes a matched part of an ordinary row before propagation. The [review](paired-review/core-review/review.md) checks the residual inequality and the local classification.
3. [Two covers](fund.md) spend both allowances of idle owners and defer only the choices that can affect both covers. [Changing an ordinary witness](shared.md) removes the distinct-label condition. The [first review](paired-review/fund-review/review.md) and [shared-label review](paired-review/fund-review/shared-review.md) identify the role of an idle receiver. Section 1 of the latter argument now specifies this hypothesis.
4. [The minimum-degree argument](degree.md) treats the remaining four-cycles and compares two packings with the same head graph. It removes the expansion requirement. Its [review](paired-review/degree-review/review.md) includes the checks on coincident tips.

The reviews are agent-assisted. Run the commands in each review directory with Python 3.11 or later, assertions enabled, `shasum` and `diff`. Expect all recorded input digests to match and no output from the differences. No Lean or Rocq verification.

## Packed legs and paired dependencies

The [paired-dependency reduction](resolve.md) permits a common incoming leg that is already packed, without either of the earlier pairing safeguards. It retains the rank, native packing and one-leg assumptions and the three explicit local tests of its Section 1. The unrestricted matching transfer remains open.

1. [Packed common legs](packed.md) uses a larger head graph for the comparison. A local pairing condition initially protects the leg. The [independent check](paired-review/packed-review/review.md) includes an example where simply deleting that condition breaks the cover.
2. [Retiring a source](retirement.md) allows a single protected contact to cover a star of sources. A source that has already contributed to a comparison can lose its assignment without losing the base needed then.
3. [Resolving the paired dependencies](resolve.md) uses an exchange of seven packed triangles for eight to prove the relevant partner has a single internal contact. Retirement can therefore handle that partner. The [independent check](paired-review/retirement-review/review.md) includes a rank-17 instance and all 972 orders of its designations.

The [earlier collision analysis](obstructions.md) explains the problem that motivates the exchange. The two review records give reproduction commands. Both reviews were agent-assisted. No Lean or Rocq verification.

## Relaxing the local exclusions

The three extensions below give the same inequality. They retain the three equal packing numbers, the packing by triangles with two heads and the one-leg hypothesis at exposed tips.

1. [Paired supports](paired.md) removes item 2 of the original statement. A contact can support both its owners. A collision at the third base can then be handled by a comparison using that contact.
2. [Local witness tests](witnesses.md) replace the exceptional-edge restriction in item 1 with sufficient conditions on actual contacts and possible requests. Two requests at an idle owner may be paid together on a common free leg.
3. [Deferred designation](joint.md) removes the restriction on hard matching contacts at that owner. An available source on the opposite leg supplies a permanent step immediately, reserving a payment that will still be available if the second request arrives later. This version requires the common incoming leg to be free and no ordinary contact at the receiving owner.

The [first review](paired-review/review.md) includes an example of rank nine where deleting the hard-contact safeguard breaks the earlier procedure. The [second review](paired-review/joint-review/review.md) checks the revised argument and all eight eligible orders on that example. Both were independently agent-assisted. Reproduce the [paired and local checks](paired-review/review.md#6-reproduction-and-interactions) and the [designation checks](paired-review/joint-review/review.md#4-reproduction-and-limits) from their respective review directories. The latter include 76,602 complete choices on eight examples and 1,116 further regression runs. The [example guide](joint-tests.md) explains what the individual tests check.


## Checks

Use Python 3.10 or newer with assertions enabled. From here run the [three checks](review.md#reproduction-and-adversarial-examples). Expect empty differences. They cover eight examples, six more adversarial graphs and both choices for a final provisional edge. The argument itself is independent of these computations.

ProgramComputer used OpenAI Codex for research, writing, implementation and independent agent-assisted review. The review identified an ambiguity about which requests must be met. Lemma 2 now states that the base payment need not meet them.
