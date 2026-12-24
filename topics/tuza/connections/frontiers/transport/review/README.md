# Independent check of the type 3 exchanges and cover bounds

24 December 2026. Nonblind, agent-assisted mathematical review by a separate OpenAI Codex agent. I read the [pair proof](../proof.md), [triple proof](../triples.md), [coupling argument](../coupling.md) and [checker](../verify.py) against the packing-unit definitions in the repository. I checked the parts of the unit, tip and forest arguments used here.

**Verdict.** The pair lemma, two-mark lemma, cover estimates and examples pass as partial results. They apply to any maximum triangle packing in a finite simple graph. The chosen family can be any subset of the type 3 exceptional owners. There is no forest, size, tightness or minimality hypothesis. The arguments do not prove Tuza's conjecture in general or for all families consisting solely of type 3 owners. This review addresses mathematical validity and scope. It makes no priority claim. There is no Lean or Rocq verification.

## Repacking and pair demands

The unit partition and the statement about triangles in $R$ are the unconditional parts of the [unit lemma](https://github.com/ProgramComputer/open-math-research/blob/d7b44f32e3ae7115121b1fb89a1e8b71246a6e3d/topics/tuza/connections/packing-units/units.md). A unit's only packed edges come from its own packed faces. Distinct units meet in at most two vertices, and their shared edges are unused. These facts apply to the original packing throughout. Once the replacements are chosen together, no assertion about the units of the new packing is needed.

The [tip argument](https://github.com/ProgramComputer/open-math-research/blob/d7b44f32e3ae7115121b1fb89a1e8b71246a6e3d/topics/tuza/connections/packing-units/path.md) gives uniqueness of the common neighbor in $R$ on **each** owner edge for type 3. In particular units through two different vertices of the same type 3 owner cannot coincide or share an edge. The [local forest lemma](https://github.com/ProgramComputer/open-math-research/blob/d7b44f32e3ae7115121b1fb89a1e8b71246a6e3d/topics/tuza/connections/packing-units/interactions/forest/forest.md#the-local-packing-obstruction) uses no acyclicity in its exchange. Applying it on both sides allows at most one pair demand per pair of chosen owners.

For two incident required edges, if both are packed in distinct units, a shared edge of these units must contain the common vertex. One unit can avoid that edge too. If just one required edge is packed, its unit must also avoid the other when present there. In a five-clique any two forbidden edges admit a packing of size two by choosing the common vertex outside their endpoints and using one of the three matchings on the remaining vertices. In a four-clique the only obstruction for two forbidden edges is disjointness.

In the first exchange with equal tips, the unit through $act$ is separated from the changes through $v,b,d$ by the terminals $a,c$. The changes at $bt,dt$ require the incident-edge rule. With distinct tips the same separations hold for $ac$ and for the pair $vt,vs$. No single unit contains both $bt$ and $ds$, since then $bs$ would give a second common neighbor on $vb$. Thus the only possible obstruction is the pair of four-cliques sharing the edge opposite both packed spokes.

For the second exchange, the private vertices of $L$ have no edge in $R$ to $t$ by the shared-edge observation for $B,L$. Consequently neither lies in $A$. The same argument applies to $M,B$. A unit through $a$ or $z$ cannot meet $L$ in an edge. It misses $p,q$ by tip uniqueness, and the remaining edge $ds$ is packed in $L$. A unit through $b$ sharing an edge with $L$ must contain $b,p,q$ and hence is $B$. These facts and their symmetric versions account for every possible interference of a terminal change with $L,M$. The units $L,M$ themselves cannot share an edge since their only possible common vertices are $d$ and $s$, and $ds$ is packed. The changes at $A,B$ can avoid the shared edges when required, because the assignment at each is distinct from the opposite spoke.

The new owner edges are all distinct. Among edges in $R$, only the two assignments at $z$ can coincide. When both are spokes, replacing $zds$ by $cds$ removes the repetition. The edge $cs$ is distinct from $fu$ since $c\ne f$ in this case. A unit on $cs$ is separated from changes through $z$ and from $L$. It cannot share an edge with a unit on $be$. Otherwise $s,e$ are private vertices joined by $se$ in $R$, since $bs,ce$ are absent from $R$. If a unit on $cs$ shares an edge with $M$, the edge contains $s=u$, and omitting that vertex in $M$ frees both required edges. A unit on $ac$ differs from $A$ because $ct$ is absent from $R$. Thus freeing $ac,cs$ as incident edges respects both other changes. At most one changed unit contains $cs$.

There is a shortcut for the mixed repetition $j=b$, $e=s$. Then $bs$ is an edge of the type 3 owner $Z$. Both $p$ and $q$ are common neighbors of $b,s$ in $R$ by $B,L$, contradicting uniqueness on $bs$. The separate repair proposed for this case is unnecessary. This also explains why a mixed example with the specified faces cannot be maximum.

Two distinct demands on different edges of the same owner can therefore share only their connector as an edge. They must share that edge since a disjoint pair would augment. All the demands at such an owner have that connector, so there are at most two. Orienting the remaining paths and cycles gives at most one prescribed edge per owner. Every such edge is marked by the first exchange. An owner with no prescription can choose any mark since three unused spokes would place it in a four-clique unit.

## Three-owner demands

All six owner vertices are distinct because any further identification repeats an owner edge. A tip lying in another owner would put its spoke from their shared terminal in the exceptional edge set. Hence only tip-to-tip identifications remain.

No unit containing a private spoke can contain a terminal. The only possible new terminal $v_i$ would imply $t_i=t_j=t_k$ by uniqueness on the other two owner edges. The edge $v_i x_i$ would then violate the equal-tip exclusion. A unit containing two private spokes would likewise give a common tip and a forbidden connector between the private vertices. This explains why changing a terminal unit cannot pick up a private spoke that was originally unused.

With one private spoke packed, its unit can interfere only with the choice at the opposite terminal. Both cyclic choices could fail only if the two terminal units contain that terminal and the same two endpoints opposite the private spoke. They must then coincide, forcing equality of the two competing tips. If all tips agree, the required edges are incident, so there is no obstruction. Otherwise the stated noncyclic assignment avoids the terminal in question. The two assignments at the repeated terminal are distinct and incident. No further case remains. Hence every demand among three chosen owners contains at least two marks.

## Budget and examples

The cover proof buys all three edges at each of the $m$ remaining exceptional owners. I recommend stating this directly in the theorem in place of “arbitrary purchases” to avoid a universal reading. Each request counted with multiplicity contributes at most half a payment on average within its unit. Buying all packed edges suffices for $N\ge 2w$ in a unit with $w$ packed faces. Below that threshold a four-clique accommodates one requested edge and a five-clique accommodates any two, with one extra purchase if needed for three. Summing the floors gives at most $\lfloor r/2\rfloor$ extra payments for the $r$ prescribed spokes. The stated bound follows. The random-cut estimates condition on the actual requests, so dependencies between owners cause no loss. A free owner costs $9/4$ in expectation before sharing and requests a spoke with probability $1/4$ per mark. A fixed owner costs at most three in expectation and makes one request. These give the two stated coefficients after subtracting the guaranteed savings.

The coupling computation correctly separates the all-zero cost for pairs from the symmetric monochromatic cost for pairs and triples. The maximum-cut formula computes the latter exactly. Repairing a labeling and its complement bounds the residual integral cover size from above. This does not claim that the bound equals the minimum cover size. The sufficient condition with $2m+f$ follows by taking the floor after combining the costs.

For a triangle-free input graph, the special vertices of each added clique force all triangles except the indexed outside triangles into their displayed cliques. No outside triangle can extend to a four-clique, since that would require a triangle of the input graph. Using $w>0$ outside triangles consumes $2w$ different index edges at $v$. For at most one of those indices can the first two cliques both supply a face, because this requires $pq$. Thus at least $2w-1$ cliques are lost. The two-star example has the same count using original tree edges. No triangle spans opposite private leaf sets. The two bipartite graphs create exactly the specified outside triangles. The odd-cycle obstruction concerns fixed prescriptions and simultaneous fair marginals. Choosing different first purchases can remove it.

## Finite checks

I used Python 3.13.5 with assertions enabled. From the parent directory, with Python 3.10 or later, run

```sh
python3 -B verify.py | diff -u verify.log -
python3 -B review/check.py | diff -u review/check.log -
```

Both comparisons returned no differences. The [independent script](check.py) and [log](check.log) cover every maximum unit packing and every request multiset through $2w$, as well as the following tests.

* The second exchange has 136 choices of shared endpoints and partial identifications between $(c,d,s)$ and $(e,f,u)$. Forty satisfy the script's basic edge tests. These include some patterns that fail stronger necessary conditions for maximum packings. In each of the forty concrete configurations the indicated assignment gives an extra triangle, with 33 direct assignments and seven repaired ones.
* In 448 three-owner configurations the test varies tip coincidences, packed terminal spokes and a possible shared opposite edge. Sixteen of these configurations block both cyclic assignments but admit the proposed alternative.
* For all 440 labeled triangle-free inputs of orders zero through five, the constructed graph has the expected units, marks and residual demand graph.

These tests do not enumerate arbitrary ambient unit intersections. The written exchanges handle those intersections. The maximum-cardinality arguments for the unbounded constructions use the clique count above.
