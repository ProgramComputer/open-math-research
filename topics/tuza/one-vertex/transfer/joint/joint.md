# One terminal for two requested legs

Reviewed partial theorem for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), ProgramComputer with OpenAI Codex, 29 December 2026 UTC. [Independent agent-assisted review](REVIEW.md). No Lean or Rocq proof.

This concerns the [stronger matching transfer in TUZA-29](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md#L17). It uses the two exchanges and path count of the [independent-head cut](https://github.com/ProgramComputer/open-math-research/blob/e32324954f4ad8a4d155adacbd01f5a76eaf7108/topics/tuza/one-vertex/transfer/cut/global-cut.md). The difficulty is that two paths can request opposite legs of the same packed triangle. Counting this triangle once per request could overestimate the size of a packing.

## Idea

A cover starts with a budget of one edge per packed triangle. We choose the extra edges using a directed vertex cut. To bound its cost, we turn disjoint paths through the network into edge-disjoint triangles in the original graph.

When a packed triangle joins two rows, we can pay for both its legs with its original allowance and just one extra edge. Once triangles on the heads are covered separately, we can drop the base if we buy one spoke and meet the alternate requests at that row. Both ends can now ask for the same payment. A single terminal represents that payment and can end just one disjoint path.

A path that continues through the same owner must supply a different packing triangle. For paths that still need a triangle at the final matching step, we use only a suffix. We discard its entire prefix through the last such owner, including all possible conflicts with the owner used to pay for a different path. The first subsequent mixed base becomes the start of the shorter path. This handles arbitrary chains and cycles provided this new start has no unprotected short route to a forbidden end.

## Setting and tests

Let $F$ be a finite simple graph, $U$ a subset of its vertices called heads, $M$ a matching in $F-U$, and $x$ new with neighborhood $U$. Write $F+xU$ for the resulting graph. Use $\nu$ for the maximum number of edge-disjoint triangles and $\tau$ for the least number of edges hitting all triangles. We call the packing number the rank. Assume

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q
$$

and fix a packing of $q$ triangles in $F-M$, each with exactly two heads. Call these packed triangles **owners**. An owner $abR$ has a head edge (the **base**) $ab$ and two **legs** $aR,bR$. Its native tip $R$ is an exterior vertex, meaning a vertex of $F$ outside $U$. A leg is an edge from a head to an exterior vertex. It is free if the packing does not use it. The new edges $xa$ are spokes. An alternate on $ab$ is a triangle $abT$ of $F$ at another exterior tip. A contact $aRS$ is a triangle of $F$ with one head $a$ and exterior edge (label) $RS$. It is ordinary if the label is outside $M$.

Every maximum packing in $F-M$ uses every head edge. An unused head edge $ab$ would give an extra triangle $xab$ in $(F-M)+xU$. In the chosen packing each head edge therefore has a unique owner. No exterior triangle exists and every contact uses a packed leg by the rank in $F$. Both legs of an ordinary contact are packed. Otherwise move its sole incident owner to its spoke triangle and add the contact in $(F-M)+xU$.

Choose a set of heads containing all heads of ordinary contacts. Call its members rows and the remaining heads columns. Call a base between rows joint. We also call the owner of a joint base joint. A mixed base has one row and one column, the row written first.

An ordinary contact is pure if both legs belong to mixed owners. A mixed base is required if its native row leg has a pure contact. It is forbidden if some alternate has free row leg. A required base that is not forbidden is good.

On each matching label with a column contact, designate one column contact and call its two tips exposed. A mixed base is a sink if forbidden, or if non-good with unexposed native tip. A mixed base that is neither good nor a sink is internal.

For each joint owner choose zero, one or both legs to be live. A live leg $aT$ of $acT$ can propagate at $a$ to $aV$ on every alternate $acV$. Call the other legs of joint owners dormant. Use the following tests.

1. Every triangle with all three vertices in $U$ has a base joining two columns, a forbidden mixed base or a joint base with no live leg.
2. Every alternate $acV$ of a joint owner with live leg at $a$ has $aV$ packed. If $aV$ belongs to a mixed owner, it cannot be a forbidden one with exposed tip. If $aV$ belongs to an internal mixed owner $abV$, impose the following extra condition. For every alternate $abW$ with $aW$ on a forbidden mixed owner at an exposed tip, $bW$ belongs to a column-to-column owner.
3. Ignore matching labels with designated contacts. Assign every other contact using at least one joint leg to one such joint owner. At each joint owner list the edge sets of all its assigned contacts. For each dormant leg $aT$ requested by an alternate, also list the singleton $\lbrace aT\rbrace$. Here a request means that $aT$ occurs at $a$ on an alternate of a non-sink mixed base in row $a$ or of a joint owner with live leg at $a$. Require all sets in any one nonempty list to have a common edge.

**Common-terminal theorem.** Under the stated packing hypotheses, if some choice of rows, designated contacts, live legs and assignments satisfies tests 1–3, then $\tau(F+xU)\le 2q$.

Test 1 keeps a base on every head triangle. Test 2 ensures that a short path continuing through a joint owner still has enough options to find a packing triangle. Test 3 ensures that one extra edge suffices when we keep a joint base.

For example, with both sides live, test 3 holds at a joint owner if all its assigned contacts share one label, even for ordinary contacts on opposite legs. With one side live the dormant side can receive any number of requests if all assigned contacts use the dormant leg. Test 2 is automatic when all relevant alternates have packed legs on the live sides at unexposed tips. There is no bound on the number of incoming requests to either leg.

## Two exchanges

The earlier exchanges work with pure contacts. The restriction to pure contacts ensures both partners are mixed.

**Lemma 1.** A mixed base $ab$ that is both required and forbidden belongs to a pair $ab,ah$ of such bases with owners $abR,ahS$. The contact $aRS$ is the only pure contact at either native row leg. There is a column-to-column owner $bhV$ with $aV$ free. Different such exceptional pairs have different column bases.

*Proof.* Choose a pure contact $aRS$ and a free witness $aV$ for $ab$. With partner $ahS$, in $(F-M)+xU$ replace $abR,ahS$ by $aRS,xah,abV$. If $bV$ is packed in $bdV$, move that owner to $xbd$. Base uniqueness gives $d\ne a$. The replacement gains one triangle if $bV$ is free or if $d\ne h$, since the two spoke triangles in the latter case have disjoint spokes. Thus $bhV$ is an owner. For the chosen $V$, the owner of $bV$ fixes $h$ and then the owner of $ah$ fixes $S$. The alternate $ahV$ with $aV$ free makes $ah$ forbidden too. Exchanging $b,h$ now gives uniqueness from the other side.

If a second pair uses the same column edge, its row $f$ differs from $a$, and its free witness must use the same tip $V$ by uniqueness of the owner of $bh$. Write its owners as $fbP,fhQ$. Equality $PQ=RS$ forces $P=S,Q=R$, giving an ordinary contact at the column $b$. Otherwise replace the four mixed owners and $bhV$ by

$$
aRS,\quad fPQ,\quad xah,\quad xfb,\quad abV,\quad fhV .
$$

The contacts use distinct labels and distinct rows. The spokes are all different. The last two triangles use the two free legs and the two released legs at $V$. Thus the five owners yield six edge-disjoint triangles, a contradiction. $\square$

**Lemma 2.** If $ab$ is good and its alternate $abT$ uses the leg $aT$ of a forbidden mixed owner $acT$, then $bT$ belongs to a column-to-column owner.

*Proof.* Take a pure contact $aRS$ on $abR$ with partner $ahS$. The partner base is good, since its being forbidden would make $ab$ forbidden by Lemma 1. Choose a free witness $aV$ for $ac$. Neither $bV$ nor $hV$ exists or a good base would be forbidden. The four tips are distinct by freedom and the base types. In $(F-M)+xU$ replace $abR,ahS,acT$ by $aRS,xah,abT,acV$. If $bT$ or $cV$ is packed, move the corresponding owner $bdT$ or $ceV$ to $xbd$ or $xce$. We have $d\ne a,c$ by base uniqueness and disjointness at $T$, and $e\ne a,b,h$ by base uniqueness and the missing legs at $V$. If $d=e$ take $xbd,cdT$ in place of those two spoke triangles. The base $cd$ then belongs to $ceV$, and the legs $cT,dT$ were released and are unused. Unless $d=h$, these replacements gain one triangle. Thus $bhT$ is an owner, with both $b,h$ columns. $\square$

## Common terminals

We build a directed network. All types of vertices below are distinct. Use one vertex for each mixed base. The good bases are sources and the mixed sinks are sinks. For each joint owner $acT$ use one sink $t_{ac}$ and a separate vertex for each live leg. Add an arc from each such leg to the same sink $t_{ac}$.

From each mixed non-sink in row $a$ and each live leg in row $a$ draw arcs for every alternate at its base. The leg $aV$ of this alternate is packed by non-forbiddenness or test 2. If mixed, go to its mixed vertex unless that vertex is good. If live, go to its leg vertex. If dormant, go directly to its joint sink. Every continuation stays in the same row.

Give every contact label a single source and each row a sink. Add the following direct arcs from labels to sinks, keeping one witness per arc.

- A matching label with a designated contact has only one arc to a private sink.
- Each assigned contact gives an arc to its assigned joint sink.
- A pure contact of good bases gives an arc to its row. For a pure contact of an exceptional pair go to one of its mixed vertices, preferring an unexposed tip. Lemma 1 exhausts the pure cases.
- A remaining contact is on a matching label with no column contact. Its head is a row. All its packed legs are mixed, and at least one is packed. Both tips are unexposed because $M$ is a matching. If any packed leg belongs to a non-good mixed owner, go to that sink. Otherwise go to the row.

Let $C$ be a minimum vertex cut separating all sources from all sinks, with endpoints allowed. Call a vertex reached if reachable from a surviving source after deleting $C$. Let $S$ consist of the good mixed vertices and the reached mixed vertices.

## The purchases

Allow one edge for each cut vertex. A label or private sink buys its label. A row buys its spoke. A mixed vertex in $S$ buys its base, and every other mixed vertex buys its row leg. A live leg vertex buys its own leg. We specify the joint sink purchase below.

In addition spend one purchase per owner. A mixed owner buys its base unless its vertex belongs to $S$ and its row spoke was bought, in which case it buys its row leg. A column-to-column owner buys its base.

Call a joint owner active if some live leg at a row with purchased spoke is reached. For an active owner the joint sink belongs to $C$, since it has an incoming arc from that reached vertex. Spend the initial purchase and the joint sink payment on the two native legs. For an inactive joint owner buy its base. If its sink is in $C$, use the extra purchase on the common edge in test 3 if the list is nonempty. This completes the purchases within $q+|C|$.

Every direct arc from a label to a sink has an endpoint in the cut. A private sink and its label both pay for the same edge, covering all contacts on that label. For an assigned contact whose label is unpaid, the joint sink must be cut, so its owner either pays both legs or pays the common edge. For an arc to a row, buying its spoke also pays a good leg of the supplying contact. Arcs to a mixed sink pay its row leg if the label is not bought.

Test 1 covers all head triangles because every forbidden mixed base is a sink outside $S$, every joint base without a live leg is inactive, and every column-to-column base is bought. For any unpaid base we have bought a native leg and a row spoke, meeting the owner and the spoke triangle respectively. Take that row $a$, using a reached live leg to choose the row of an active joint owner. The relevant vertex is reached, since even a good mixed base in the cut has paid its base.

Thus each alternate at that base makes a request in row $a$ from a reached tail. At a good mixed successor the row leg was bought. Every other successor is reached or cut. A reached mixed vertex in this row buys its row leg. A reached live leg activates its owner. A cut mixed successor outside $S$ or a cut live leg buys its own leg. A dormant request leads to a cut joint sink and is met whether the owner is active or inactive. This covers all alternates on unpaid bases.

## Packing the path certificates

By the vertex version of Menger's theorem there are $|C|$ pairwise vertex-disjoint source-to-sink paths including endpoints. Equivalently, split each vertex with an arc of capacity one. Give all links and the connections to a common source and sink capacity greater than the number of vertices. Integral max-flow min-cut then yields the paths. We construct a packing of the same size in $F$.

For a path to a private sink take the designated column contact. For one to a row take its witnessing contact. Such contacts have distinct labels, the row witnesses have distinct heads, and every packed leg in any row witness belongs to a good mixed owner by the label rules. Since the designated labels form a matching, at most one column leg per exposed tip is used, none at unexposed tips.

For each path to a joint sink take the native joint triangle. Only one path per joint owner can end there. These owners are disjoint from all witnesses above. We shall never again use any joint leg or joint base, even if a different path passes through a live leg of that same owner.

For each path ending at a mixed sink with unexposed native tip take its native owner. Its row leg belongs to a non-good base. The direct row witnesses cannot use it, and no previous choice has used its column leg.

A label path to an exposed mixed sink comes from a pure exceptional pair with both tips exposed, since the label arc prefers an unexposed tip. Take the head triangle $abh$ in Lemma 1. If another path ends at the other member of the pair, take the reserved contact $aRS$ for that second path as well. This label is used by only one source path. The two row legs have no other pure contact, and assigned contacts were replaced by joint owners. Matching witnesses at these tips are column contacts. Lemma 1 and the fact that both mixed vertices are sinks ensure that these head triangles conflict with no other choice.

The remaining paths start at good mixed bases, since all paths from labels have been handled. They end at forbidden mixed bases with exposed tips. For such a path discard its prefix through its last live leg if there is one. The remaining segment consists of mixed vertices. Its first vertex is good if nothing was discarded. Otherwise the first vertex is internal, since a good successor receives no arc, a sink cannot occur internally, and test 2 forbids going straight from the last live leg to an exposed forbidden endpoint. In either case the segment has at least one arc. Every vertex after the first has exposed tip and is not good.

For each position after the first write its native owner $acT$ and predecessor base $ab$, with $b,c$ now both columns. The two available triangles before removing conflicts are $acT,abT$. They use the same first leg $aT$ and offer two distinct column legs $cT,bT$. If the segment has just one arc, $bT$ belongs to a column-to-column owner. Lemma 2 gives this when the segment starts at a good base. Test 2 gives it when the first base follows a live leg. Thus $bT$ lies outside the entire list of native mixed column legs. The first legs of all positions are distinct and unused. Every packed leg of a row witness belongs to a good base. If an exceptional contact was taken, both corresponding paths have already been discharged. All candidate bases belong to their own segments and were unused by the earlier choices.

Match each remaining path to one available column leg at any of its positions. A one-arc segment has only one position, so it must contribute a full unit to the count. Longer segments can spread this requirement over at least two positions. In any subfamily give the one position in each one-arc segment weight one and the positions in longer segments weight one half. Each segment has total weight at least one.

At tip $T$ the $k$ positions offer $k$ different native column legs, at most one lost to a column witness. If a one-arc segment is represented, it offers an extra column leg outside this list, leaving at least $k$. Otherwise $k-1\ge k/2$ for $k\ge2$ and a lone position still has one of its two options.

Different tips offer different legs. Summing over tips gives at least as many available column legs as paths in the subfamily. Hall's theorem now gives a distinct column leg to each path. Use its witnessing triangle. The first legs, second legs and bases are each disjoint and of distinct edge types. This constructs $|C|$ edge-disjoint triangles in $F$.

It follows that $|C|\le q$, proving the common-terminal theorem. $\square$

## Scope

This permits opposite requests and even contacts on both legs. It does not give arbitrary joint owners. A dormant request and an assigned contact on the opposite leg need not have a common edge. Activating the dormant leg to repair this may force propagation toward a free leg. A head triangle may prevent dropping a joint base. The general matching transfer and Tuza's conjecture remain open.
