# Independent review of the weighted switch criterion

28 December 2026 UTC. Agent-assisted review of a proposed partial theorem for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). I did not develop the submitted argument. This was a mathematical review with computational checks. There is no Lean or Rocq verification.

**Verdict.** The revised [weight argument](potential.md), its [scope addendum](potential-scope.md) and the underlying [terminal argument](terminal.md) pass. The family in §4 separates the stated tests and proves the claimed cost when all bases must be kept. No argument here establishes that a suitable switch set or feasible weights always exist. The general transfer and Tuza's conjecture remain open in this work.

I reviewed the following drafts before link and Markdown edits, identified by SHA-256 prefixes.

| File | Version |
| --- | --- |
| `terminal.md` | `01e1cacdea495943` |
| `potential.md` | `ed29e48f18225ea2` |
| `potential-scope.md` | `e525bab6c1493254` |
| `potential-check.py` | `092bf6c29d38566b` |

## Exact claim and use of the packing assumptions

The [AI Math Experiments question, TUZA-29, proposed stronger transfer](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md#L13) has $M$ a matching outside $U$, $`R_0=F-M`$, $`\nu(R_0)=\nu(F)=q`$, and every edge of $F[U]$ in the support of every maximum triangle packing of $`R_0`$. It asks for $\tau(G)\le 2q$ with $G=F+xU$. The addendum requires in addition a maximum packing made of two-head triangles, independent active heads and a successful switch test. It uses the correct old packing number and needs no maximality of $M$.

In the original terminal argument $`K=R_0+xU`$ has packing number $q$. Any maximum packing of $`R_0`$ missing a head edge could be augmented through $x$. Thus the compulsory-edge hypothesis follows. In the chosen packing every head edge is a distinct base. Maximality in $F$ excludes wholly exterior triangles and contacts with no packed leg. An ordinary contact with one packed leg could replace its owner in $`R_0`$, losing a compulsory base at unchanged size. This proves that both its legs are packed, even under the addendum.

For the original one-step argument, if $aT$ is free then $T$ differs from both endpoints $R,S$ of the ordinary contact $aRS$. With $abR,acS$ removed, $abT,aRS,xac$ are mutually edge-disjoint. The only possible further packed edge is $bT$. If its owner is $beT$, remove that owner and add $xbe$. Base uniqueness gives $b\ne c$ and $e\ne a$. Triangle-freeness gives $e\ne c$. The spokes thus do not conflict. Either way the gain in $K$ is one. Consequently a required base cannot be forbidden under the original assumptions.

## Lifting and buying edges

An available leg belongs to one switched base, and its head is in $A$. Every ordinary leg is available. A terminal has a retained owner, as its alternate lies on a switched, hence nonforbidden, base. Independence of $A$ puts the mate outside $A$. This gives at most one terminal per retained owner. There is no use of the one-step argument here once $S$ is supplied.

For an arbitrary incidence matching, the selected head contacts have different heads and labels. A fresh contact cannot meet an ordinary contact on a leg. Among contacts on $M$ the selected labels have disjoint endpoints. Every contact touching a terminal is assigned to some terminal and is discarded in the lift if selected. This last convention handles a contact with two terminals or with both a terminal and an available leg.

The provisional retained owners are distinct packing members. Only a kept contact on $M$ can block a mate at $T$. Such a contact is unique there and prevents selection of a terminal-to-label incidence at $T$, since that incidence would use the same label. Thus every matched terminal there has a selected alternate. A shift uses the terminal and a new leg outside $A$. Hitting another selected mate gives exactly the next directed arc. Acyclicity prevents any repeated mate, including a return to the blocked mate. The last leg is outside the selected mates. No other contact can interfere there. Two repairs at opposite ends of one label use different exterior vertices. The new bases are distinct globally by the right endpoints of the incidence matching, and no retained base is switched. This proves the full lift to $F$. In the terminal note it is sufficient to exclude cycles reachable from the stated starts.

König's theorem bounds the cost of a bipartite vertex cover by $q$. After replacing selected fresh vertices by their neighbors, buy the selected labels, **selected switched bases**, terminal legs and spokes. Each owner supplies one further edge. A selected head causes every available leg on that row to be bought. Each omitted base therefore has its owner and its triangle through $x$ met. Every other page has either a purchased available leg or a terminal incidence whose base was omitted, forcing purchase of that terminal. Contact incidences ensure payment on the label, terminal or available leg. Under the addendum every head triangle has an edge joining two heads outside $A$. Its base is always bought, as required.

The earlier draft omitted selected switched bases from its explicit purchase list and was ambiguous about which labels have disjoint endpoints. Both points were corrected during review. For the first, take owners $abR,acS,adT$ plus $RS,bT$ and $M=\varnothing$. All three ranks are three. Take $S=\lbrace ab,ac\rbrace$. The incidence edges are $a$ to $RS$ and $aT$ to $ab$. The minimum cover selecting $a,ab$ leaves $abT$ uncovered if the selected base is skipped.

## Weights, potentials and the alternative

The native bases at $T$ form a matching since no two owners there can share a leg. A directed cycle in the retained subgraph replaces nonpositive native edges by strictly positive cross edges. Keeping the other native edges fixed gives a heavier perfect matching on the same endpoints. This verifies the sufficiency of the positive set, including zero weights on the retained side.

Every competing perfect matching differs from the native one by disjoint alternating cycles. The length of arc $a\to d$ in the draft subtracts the destination native weight $`w_{db}`$ from $`w_{ab}`$. Sums around cycles are exactly the weight changes. When no cycle has positive length, a longest walk starting at each vertex exists by deleting closed subwalks of nonpositive length. Prepending an arc gives the stated potential inequality. The simpler order test also works. For each $b$ the lower bounds $`u_d+1`$ from forbidden neighbors are at most all upper bounds $`u_a-1`$ from required neighbors. An absent side imposes no bound.

For the cycle inequalities $z\cdot w\le 0$, use nonnegative multipliers $`\lambda_z`$. Write $\alpha$ and $\beta$ for the nonnegative multipliers on the required and forbidden sign inequalities, extended by zero to all coordinates. Since weights are unrestricted real variables, Farkas' alternative for infeasibility gives exactly

$$
\sum_z\lambda_z z-\alpha+\beta=0,
\qquad -\sum_e(\alpha_e+\beta_e)<0.
$$

When the two sign sets are disjoint, $v=\alpha-\beta$ is nonzero and has precisely the stated support and signs. Conversely such a $v$ has strictly positive dot product with any sign-feasible $w$ and nonpositive dot product with any weight vector satisfying the cycle conditions. All head sums vanish because each cycle uses its endpoints once on each side. A single nonzero sign therefore requires the other sign too.

As a direct algebra check, consider native pairs $ac,db$ at one tip and $ae,dc$ at a second tip. The two swap vectors add to $ab+de-db-ae$ in edge-coordinate notation. The intermediate $ac,dc$ cancel. Requiring $ab,de$ and forbidding $db,ae$ contradicts the summed inequalities by at least four, even though either inequality alone admits weights. This checks the signs and cancellation only. It makes no assertion that these data satisfy the graph rank assumptions.

## Scope tests for the addendum

I enumerated the triangles from the edge sets below and all pairwise edge-disjoint subsets. Use $M=\varnothing$ and all lowercase vertices except $x$ as heads. Each example uses exactly the listed owners' edges and extra edges.

* For $abR,acS,bcT$ plus $RS,aT$, the unique maximum old packing is the displayed one and $\nu(K)=3$. Both $ab$ and $ac$ are required and forbidden. There is a head triangle.
* Replacing $bcT$ by $bdT$ gives triangle-free heads and a unique maximum old packing of size three. Now $ab$ is both required and forbidden and $aRS,abT,xac,xbd$ give $\nu(K)=4$.

Both examples have one active head and no nontrivial alternating cycle. They justify the preliminary overlap check in the addendum. Omitting it would give a false Farkas criterion under the weaker hypotheses.

Both relaxations can also apply in a successful instance. Take $abR,acS,adT,beT,bcY$ plus $RS,aV,dV$. The only two maximum old packings are the displayed one and the one replacing $adT$ by $adV$. All bases are compulsory. There is a head triangle $abc$, and $aRS,abT,adV,bcY,xac,xbe$ give $\nu(K)=6>5$. Only $a$ is active. Set the weights of $ab,ac$ to one and that of $ad$ to minus one. All native matchings have size at most one. The seven edges $xa,aR,aS,aT,ad,be,bc$ cover $G$.

The following independent enumeration reproduces the three scope tests. Run with Python 3.10 or later and assertions enabled. Expect the rows `3 1 3`, `3 1 4` and `5 2 6`, giving the old rank, number of maximum old packings and augmented rank.

```sh
python3 -B - <<'END'
from itertools import combinations

def edges(vertices):
    return set(combinations(sorted(vertices), 2))

def maximum(g):
    vertices = set().union(*g)
    faces = [edges(t) for t in combinations(vertices, 3) if edges(t) <= g]
    best = [set()]
    for k in range(1, len(faces)+2):
        candidates = [set().union(*p) for p in combinations(faces, k)]
        valid = [p for p in candidates if len(p) == 3*k]
        if not valid:
            return k-1, best
        best = valid

for data in ['abR acS bcT RS aT', 'abR acS bdT RS aT',
             'abR acS adT beT bcY RS aV dV']:
    g = set().union(*(edges(t) for t in data.split()))
    heads = {v for v in data if v.islower()}
    q, packs = maximum(g)
    assert all(g & edges(heads) <= pack for pack in packs)
    k, _ = maximum(g | {(v, 'x') for v in heads})
    print(q, len(packs), k)
END
```

## Separating family

I reconstructed the family in §4 independently. Each group has six diagonal and fifteen other off-cycle owners. The six rows give $6(5r+2)$ cycle owners. All required bases come from cycles. Each matched pair of cycle vertices shares exactly its associated right head, and consecutive vertices share exactly their row head. At each of four $T^u$ there are nine two-head triangles, six of them nonnative. At the eighteen vertices of types $W,L,V$ there is one nonnative triangle each. This gives 42 alternates in all.

In $F$ the substitution at $`V_i`$ is safe because the new base and the new leg to $`d_i`$ occur nowhere else in an old triangle. Each selected contact on $T^u Z^u$ saves one packed leg but forces a distinct unused left leg there. If there are $k$ such contacts in a packing of size $m$, then $2m-k\le 2q-k$. This proves the upper bound. The owners already attain it in $F-M$.

In $K$ each triangle has exactly one left head. If a row with $`m_i`$ bases contributes $n$ triangles including $t$ ordinary contacts, then $`n-t\le m_i`$ and $`n+t\le m_i+2`$. An excess forces $`n=m_i+1,t=1`$ and equality in both counts. It needs $`a_i f_i V_i`$. Retaining both bases at $`d_i`$ forces $`xd_i f_i`$ and $`d_i b_i^0 W_i`$. Consuming $`a_i W_i`$ now uses $`a_i c_i W_i`$. Both possible bases at $`a_i L_i`$ are gone. Each excess thus loses at least one triangle at its own $`d_i`$. This proves the rank claim uniformly.

At each $T^u$ the three retained owners give all six directed arcs in the terminal test. Each mate meets $T^u Z^u$. Each same-group pair has two distinct displacing neighbors $`b_j^0,b_j^1`$, so the earliest row in that group fails both alternatives of the ordered-head test. The required cross-group bases and forbidden diagonal $f$-bases force opposite strict comparisons in the simpler order test. The off-diagonal weights at $T^u$ are one and the diagonal weights two. All other native comparisons are empty or singletons. The forced-base cost separates into disjoint edge sets for the odd cycles, the matched pairs of cycle vertices and the four $T^u Z^u$ labels. Each odd cycle needs the ceiling of half its length, attained by alternating row legs including the last vertex. This gives exactly $2q+3r-38$. Switching the positive bases, buying the six spokes and six $`a_iW_i`$ legs and all of $M$ instead gives $q+15r+22$. This is an upper bound on the unrestricted optimum.

I checked all $1\le r\le 13$ using independent edge reconstruction with shuffled cyclic orders. The counts of triangles in $F,K,G$ were $75r+126,90r+162,105r+180$. Each constructed switched cover met every triangle. For $r=13$, the counts were $1101,1332,1545$, with $q=444$, forced-base cost $889$ and switched cost $661$. I also ran the supplied checks with Python 3.13.5 and assertions enabled. Both comparisons printed no differences.

```sh
python3 -B cycle.py | diff -u cycle.txt -
python3 -B potential-check.py | diff -u potential-check.txt -
```

The second checker verifies the triangle classification, local ingredients and covers for three sizes. The arbitrary-size rank proofs above are mathematical arguments.

## Reviewer observation on the remaining obstruction

The following deduction uses **both** triangle-free heads and $\nu(K)=q$ from the original weight note. It is additional to the submitted proof and was later [checked separately](repetition-check.md). It adapts the consecutive-block exchange of [the ordered-head argument](ordered.md).

Suppose the Farkas certificate exists. Fix any row $a\in A$ with a nonzero coordinate in $v$. For each alternating cycle with multiplier $`\lambda_z>0`$ that introduces $ab$ in place of the native $ac$ at $a$, put flow $`\lambda_z`$ from $ab$ to $ac$. The divergence in this row is $v$ restricted to the row. Its sum is zero. A positive-divergence vertex can reach a negative one, since otherwise the reachable set has positive total divergence and no outgoing flow. Hence there is a directed path from a required to a forbidden base.

Choose a shortest such path in the positive flow graph of the row, allowing any required start and any forbidden end. Write its bases as $`ab_0,\ldots,ab_\ell`$ with respective native tips $`R_0,\ldots,R_\ell`$. For $`i<\ell`$, the alternate $`ab_iR_{i+1}`$ displaces the leg of an auxiliary owner $`b_i d_i R_{i+1}`$ with $`d_i\in A`$, because the cycle alternates against $`N_{R_{i+1}}`$. Choose a free leg $`aR_{\ell+1}`$ witnessing the forbidden last base. Append $`d_\ell`$ to the list of auxiliary heads only if $`b_\ell R_{\ell+1}`$ has an owner $`b_\ell d_\ell R_{\ell+1}`$.

**Necessary repetition.** Some auxiliary head occurs in two separate constant blocks of this list. In particular $\ell\ge 2$, at least three heads are active, and a single alternating cycle cannot by itself certify infeasibility under these hypotheses.

To see this, take an ordinary contact $`aR_0 S`$ with partner owner $acS$. All path bases and native tips are distinct by shortestness and packing. The tip $S$ is absent from the path because its base is also required and would shorten the path. The free last leg in row $a$ ensures that its tip differs from every packed tip in that row. Thus $`c,b_0,\ldots,b_\ell`$ are distinct. Each auxiliary head avoids $a$ by base uniqueness and avoids all these neighbors of $a$ by triangle-freeness.

Suppose each distinct auxiliary head occurs in just one block. Remove the path owners, the partner owner and every listed auxiliary owner. Insert $`aR_0 S,xac`$ and all the shifted $`ab_i R_{i+1}`$, including the final alternate. At the first index of each auxiliary block insert $`xb_i d_i`$. At every other index of the block insert $`b_i d_i R_i`$. Its leg at $`d_i`$ was freed by the preceding auxiliary owner, and its leg at $`b_i`$ by the native row owner. At this tip the shifted row triangle uses $`a,b_{i-1}`$, disjoint from $`b_i,d_i`$. No tip repeats, and the block-start spokes are disjoint from one another and from $xa,xc$. The replacements use each removed base exactly once. This gains one triangle in $K$, a contradiction.

A repetition in separate blocks requires two different auxiliary heads before the possibly exceptional final step. Both are active and different from $a$. A single alternating cycle with a nonzero signed witness would give a one-step path at any supported row. This excludes that possibility but leaves multi-cycle obstructions open.
