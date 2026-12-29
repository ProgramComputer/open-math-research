# Independent review of the directed cut for the matching transfer

Agent-assisted mathematical review, 29 December 2026 UTC. I read the
[transfer question](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md#L17), the [previous cut argument](obstructions/exposed-cut.md)
and the [isolated-contact reduction](contact-pairs.md) before checking
[Theorem 1 and its proof](global-cut.md). I did not consult other review reports.

**Judgment.** The proof establishes the stated partial theorem. I found no
mathematical gap. It allows all head triangles compatible with independence of
the active heads. It still assumes a maximum packing of $`F-M`$ with exactly two
heads per triangle and the three rank equalities. It does not settle the full
transfer question or Tuza's conjecture. No Lean or Rocq verification was
performed.

## Comparison with the transfer question

Here $`M`$ is a matching in $`F`$ disjoint from $`U`$. Equal rank upon adding $`xU`$
to $`F-M`$ makes every head edge compulsory, since any maximum omitting it
could be enlarged through $`x`$. The converse need not be used. In the
specified packing the bases therefore enumerate all head edges exactly
once. The argument needs no maximal choice of $`M`$. Its conclusion uses the
old rank $`q`$ even when adding $`xU`$ to $`F`$ increases the rank. In particular
the proof correctly works in $`(F-M)+xU`$ for augmentations by spokes and
ordinary contacts, and in $`F`$ for the packing that pays for the cut.

## Checks of the proof

1. **Exceptional pairs.** If a required base $`ab`$ has a free witness at
   $`V`$, the exchange in Lemma 2 can fail only if the owner of $`bV`$ is
   $`bhV`$. Its partner $`h`$ and then the tip of $`ah`$ are forced. Applying the
   same argument at the partner gives isolation on both sides. Two pairs
   sharing $`bh`$ must have distinct rows. If they share a label, the native
   tips for $`b`$ must be opposite endpoints of that label by edge-disjointness.
   This puts $`b`$ on an ordinary contact and contradicts independence. For
   different labels, even if the labels share one tip, the two contacts
   use distinct rows and distinct exterior edges. The six replacements use
   disjoint edges after removal of the five owners. This proves the
   exclusivity of the column edge used for the head triangle.

2. **One-arc paths.** The good partner in Lemma 3 cannot be exceptional
   because its only ordinary partner would then also be exceptional. In
   the proposed exchange the missing legs at $`V`$ rule out $`e=b,h`$, and
   the packing at $`T`$ rules out $`d=c`$. If $`d=e`$, the alternative $`cdT`$
   uses the base of $`ceV`$ and the two released legs $`cT,dT`$. Thus failure
   forces $`d=h`$, as needed. This supplies an extra column leg outside
   *all* native row-owner legs at $`T`$, even for several paths sharing a tip.

3. **From the cut to a cover.** A deleted good source is still in the
   switch set $`S`$. A deleted sink is outside it. Thus the omission of
   arcs entering sources and leaving sinks cannot lose a crossing from
   $`S`$ to its complement. On a label with a private sink the cut must
   pay the label. Every other label arc that survives at its source is
   covered by a selected sink. An unpaid row base forces both the spoke
   and the native row leg, and every alternate is covered by a switch or
   the crossing arc. Every head triangle contains a paid column base.

4. **From paths to a packing.** An owner taken at an unexposed sink is
   safe from a directly lifted row contact by rule 4 and the good-base
   condition. If the rule 2 endpoint is exposed then both tips of that
   pair are exposed. Its head triangle uses two sinks and an exclusive
   column edge. If a second path hits the pair, the ordinary contact
   uses its already reserved label and its two isolated legs. Exposed
   tips exclude any lifted matching contact using these row legs. No
   third path can hit either sink. If instead rule 2 chose an unexposed
   endpoint, its owner is used and the other endpoint remains available
   to a different path. No ordinary contact at a shared label can be
   charged twice, since labels are vertices globally.

5. **Hall's condition.** For each subfamily count slots by tip. Each
   tip loses at most one column leg. A short path there gives a spare
   leg by Lemma 3. Without a short path at least half the native count
   survives, with the second leg of a singleton slot available if needed.
   The resulting sum bounds the number of paths in that subfamily from
   below. The chosen witnesses use disjoint bases by path disjointness,
   disjoint row legs by the packing, and disjoint column legs by Hall.
   None can use an exceptional base already spent on a head triangle.

## A stress case with a shared ordinary label

Take lowercase letters as heads and uppercase letters as exterior vertices.
Use the edges of the ten triangles

$$
abR,\ ahS,\ bhV,\ adT,\ aeX,\ deR,\ fpR,\ fqS,\ pqW,\ klS
$$

and add exactly $`RS,TX,aV,fW,RI,SJ,bI,kJ`$. Set $`M=\{RI,SJ\}`$.
The only ordinary contacts are $`aRS,fRS,aTX`$, so the active heads
$`a,f`$ are independent. Both $`R,S`$ are exposed, and the contacts on $`M`$
are $`bRI,kSJ`$.

To verify the hypotheses directly, group the bases into the three triples
on $`abh,ade,fpq`$ and the single base $`kl`$. Assign $`aRS,aTX,fRS`$ to
the respective triples and $`bRI,kSJ`$ to the first triple and the single
base. These groups exhaust the triangles, allowing the triangles through
$`x`$ when present. In $`(F-M)+xU`$, each triple contributes at most three.
Indeed, taking its ordinary contact blocks the two native row legs. To
reach four now all three bases would have to appear separately at just
two tips, namely $`x`$ and the native column-pair tip ($`V,R,W`$ respectively).
Two bases at one tip share a leg. The single base contributes at most one.
In $`F`$ the same counts hold. If $`bRI`$ is taken, the first triple cannot
also use $`abR`$. Without $`aRS`$, using all three bases separately would
force both $`abV`$ and $`bhV`$. With $`aRS`$, only one further triangle in
that group can be taken, using the head triangle or a base at $`V`$.
The contact $`kSJ`$ conflicts with $`klS`$. Thus the displayed packing is
maximum in all three graphs. In $`F+xU`$ its size can rise to twelve by
replacing $`abR,klS`$ with $`xab,bRI,xkl,kSJ`$.

Choose the arcs $`RS\to ah`$ and $`RS\to fq`$ for the two exceptional
contacts. Alongside $`TX\to a`$ and the two private paths, consider
$`ad\to ab`$. If the fifth path is $`RS\to ah`$, the construction uses
both $`abh`$ and $`aRS`$. If it is $`RS\to fq`$, the first pair can no
longer spend $`RS`$. The native leg $`bR`$ is occupied by $`bRI`$, and
$`adR`$ works because $`dR`$ comes from the column owner $`deR`$.
These cases check both uses of the shared label and the spare leg in
Lemma 3. They also illustrate why the conclusion is measured against
the old rank.
