# Independent review of ordinary-label support

Agent-assisted mathematical review, 29 December 2026 UTC, [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). I did not develop [the submitted argument](support.md) or its [example](overlap.py). This is a review of a partial theorem. It is independent of my subsequent [proposed extension](local.md). There is no Lean or Rocq coverage.

**Verdict.** The proof passes. Under the stated rank, packing and structural assumptions, every path restriction disappears. This includes paths ending in joint requests, paths through isolates with repeated ordinary labels, repeated incoming bases, and returns to the designation column. The residual one-step bipartite matching always exists. It requires no lower bound on its size. The stronger last paragraph about undesignated matching labels also passes. The unrestricted transfer and Tuza's full conjecture remain open.

The prefixes below identify the original local files reviewed before packaging, link updates and notation cleanup.

~~~text
c323cf1e7c7f23f7  tuza-path-review/support.md
8de4de74296da588  tuza-path-review/overlap.py
5fd2f729ff1dd1ca  tuza-path-review/audit.py
be836f192afb5e09  tuza-redirection/redirection.md
455768df425cb35d  tuza-odd-repair/joint.md
0cc50402eb08152e  tuza-odd-repair/cut.md
3cfa9791d9efa503  tuza-tip-shift/proof.md
0449bdff5fed62f1  tuza-tip-shift/runs.md
~~~

## Claim checked

Use a finite simple graph $F$, head set $U$, matching $M$ outside $U$, and a new vertex $x$ joined just to $U$. Write $\nu$ for maximum edge-disjoint triangle packing size and $\tau$ for minimum cardinality of an edge set meeting all triangles. Take a packing of $q$ triangles with two heads each in $F-M$ and assume $\nu(F)=\nu((F-M)+xU)=q$. These premises imply $\nu(F-M)=q$. Require $F[U]$ triangle-free. Fix rows containing every head of an ordinary contact. The other heads are columns. A mixed owner has exactly one row. On each matching label with a column contact designate one such contact. Each contact on a remaining matching label must use at least one packed mixed leg. Then $\tau(F+xU)\le 2q$. In particular this works if every matching label touching a two-row owner has a column contact.

The two rank upper bounds have different jobs. In $F$ one may use designations but no spokes. In $(F-M)+xU$ one may use spokes but no matching label. A native packing with two heads per triangle leaves all exterior edges unused. Hence the first rank excludes exterior triangles and contacts with two free legs. The second rank forces all head edges to be packed and forces both legs of each ordinary contact to be packed. For the latter implication move its sole incident owner, if there is only one, to the spoke triangle on its base. Matching contacts with one free leg are allowed.

## Exchange audit

I reconstructed the three uses of the [joint exchanges](exchanges.md#joint-exchanges) and the opposite-contact exchange in [row redirection](exchanges.md#row-redirection).

* At owner $acT$, contacts $aTR,cTS$ with partners $abR,cdS$ would allow both contacts and both partner spokes for three owners if $R\ne S$. The only possible equality of the other endpoints is $b=d$, excluded by the head triangle on $a,b,c$. Thus contacts on both legs force one common label.
* At $abR$ with support $aRS$ and partner $ahS$, an alternate $abT$ with free $aT$ gives $aRS,xah,abT$ for two owners. A further owner at $bT$ moves to its own spoke. Its other head cannot be $a$ by base uniqueness or $h$ by the head triangle on $a,b,h$. At a joint request, the supporting label avoids $T$ because both support legs are mixed.
* At joint owner $acT$, opposite requests $abT,cdT$ from owners supported by $aRS,cPQ$ would have different labels. The four outside heads $b,h,d,k$ of the two sources and their partners are distinct, by base uniqueness within each side and triangle-freeness across the two sides. Replacing the five owners by both contacts, both alternates and $xah,xck$ gains one. Owners at $bT,dT$ can move to their spokes, once if common, except for $bkT$ or $dhT$. With $bkT$ use $abT,ckT,xah,xcd,xbk$ and both contacts in place of six owners. This works even if $dhT$ exists since neither $dT$ nor $hT$ is used. The other case exchanges the two sides.
* For an ordinary contact $cTV$ opposite the request $abT$ at $acT$, with partner $cdV$, the two contacts $aRS,cTV$, the alternate $abT$ and spokes $xah,xcd$ would replace four owners. The labels differ since one avoids $T$. The only obstruction to moving an additional owner of $bT$ to its own spoke is $dbT$. Thus $dTV$ exists and the partner $cdV$ is joint. Knowing $cV$ determines $d$, and knowing $dT$ then determines $b$. This proves uniqueness of the requesting base, even with many supports.

Every missed ordinary contact at a joint owner therefore belongs to two joint owners requested away from it. Applying the last exchange in both directions gives ordinary contacts on both legs of each owner. Those contacts all have the missed label. Each owner can participate in just one missed contact because only one leg was unpaid. Replacing the two payments by the label preserves coverage and loses requests from at most two sources. Equal labels across distinct missed contacts improve the count. Multiple requests from one source also improve the count of marked sources. A contact on an undesignated matching label with some packed mixed leg retains that payment in both covers. Neither endpoint can belong to a designation since $M$ is a matching.

## The two covers

A designated column contact can block at most one owner at either tip. On a label of a row-graph edge the two blocked owners have the same row. Any pure contact on that label meeting a blocked owner therefore uses that row and coincides with the edge. The support rule pays both endpoints. A pure contact involving a blocked owner on a label between two unsupported tips would force support of at least one of those owners. This proves both parts of the support lemma. It is important that a supported isolate is allowed in the bipartite graph even if its support partner is unblocked.

The spoke cover changes only bases of supported blocked mixed owners in rows with an edge. Every dropped base has its row spoke and native leg paid. At an alternate the leg in the same row is packed. If joint, the request survived since the source was unmarked. Unblocked mixed legs and supported blocked legs in that row are already paid. An unsupported target of this source lies in the right side of the bipartite vertex cover. This uses just the edge to that target. It does not depend on how any later alternate behaves.

For the base cover each selected tip $P$ has a blocked target $afP$. Incoming alternate $abP$ has $b\ne f$ by base uniqueness. The designation consumes $fP$ and cannot consume $bP$. Thus the owner displaced at $bP$, when present, is unblocked and has a column. It cannot be a joint owner whose payment has already been saved. The selected tips and incoming bases are individually distinct by the bipartite matching. Consequently all insertions can be made simultaneously, with gain $g$ for free incoming legs. Each revised row list retains at most one leg per tip across all rows. Only isolates were removed, so all old edges persist. Ordinary row matchings use disjoint labels and no designation label, giving $g+m'\le h-w$.

The possible omissions in the base cover are exactly where a second argument is needed. The original leg at a selected target cannot form a pure contact with another blocked leg because the target was isolated. It cannot form one with a displaced leg because both tips would be selected, thus unsupported. All ordinary contacts involving joint legs were covered by the joint payments alone. This leaves only edges of the revised graphs. A graph with a nonempty edge set, no triangles and matching number $m$ has a vertex cover of size at most $2m-1$. In a maximum matching, any edge must have an endpoint with no unmatched neighbor, since two different neighbors allow augmentation and one common neighbor gives a triangle. Omit one such endpoint from the matched vertices. This saving applies in at least the $k$ original rows with an edge. Empty graphs require zero payments.

The two costs add to at most $4q-2(h-w)+g+2m'\le 4q-g$. Thus one is at most $2q$. This also handles empty packings and empty bipartite graphs. For clarity, the proof could explicitly mention that the two-column payment in the base cover is an unused allowance, and that a matching is taken on owners, so no source can spend its base at two different tips. Neither is a missing hypothesis.

The earlier cut charged the cost of a cut through isolated vertices in the same cover. The tip-change test had to control returns and repeated bases across paths. The new comparison charges the same number of distinct displacements or free legs in the other cover. The run restriction remains a separate necessary condition on some paths. It is not needed here.

## Reproducible finite check

Python 3.10 or later with assertions enabled suffices. I used Python 3.13.5. From this directory run

~~~sh
python3 -B overlap.py | diff -u overlap.txt -
python3 -B rebuild.py | diff -u rebuild.txt -
~~~

Both differences were empty. The source checker branches on a maximum clique in the compatibility graph. In each prefix of its greedy coloring order a clique uses at most one vertex of each color. Branching in reverse order with that bound and checking feasibility of the native seed is valid. The checker uses the full graph with matching labels and spokes for coverage.

My [separate reconstruction](rebuild.py) constructs the owners by pairing four five-cycles, enumerates triangles by common neighbors, and computes maximum independent sets in the triangle conflict graph. A vertex with at most one neighbor belongs to some maximum independent set by swapping out its neighbor. Otherwise the recursion splits components or branches on including or excluding a maximum-degree vertex. No supplied checker or packing seed is used in the rank calculation.

The [output](rebuild.txt) gives 18 heads, 62 old triangles, 22 ordinary contacts and all three ranks 26. All 625 combinations of minimum covers of the four cycles miss exactly $aUV,dUV$ when both displaced payments are omitted. For each support choice the revised row matching has nine edges, the comparison packing has size 23, both minimum bipartite cuts yield covers of size 45, and all 1,250 choices of row covers in the second construction yield size 52. The example shows why the stated coverage argument needs the assignment. It gives no lower bound against other covering methods.
