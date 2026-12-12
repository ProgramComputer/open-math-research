# Independent audit of tight-edge page incidences

Let $G$ be a finite simple edge-minimal counterexample to Tuza’s inequality with maximum degree at most eleven and book number at most five. Let $T$ consist of the edges lying in six four-cliques. The earlier matching and endpoint theorems show that $T$ is a matching, that both endpoints of its members have degree eleven, and that their five common neighbors induce $K_{2,3}$. A page incidence is a pair $(e,p)$ with $e=xy\in T$ and $p\in N(x)\cap N(y)$.

**Verdict.** For every $S\subseteq T$, at least $|S|$ page incidences of members of $S$ have their observer outside $V(S)$. There are $|T|$ directed paths from distinct tight edges to unmatched observers that share no page incidence. In particular $12|T|\le |E(G)|$ and $11|T|\le5|V(G)|$. The ending observers of these paths can coincide. This is an agent-assisted, non-blind review of a structural theorem about a hypothetical counterexample. It supplies no Lean or Rocq verification.

## Which incidences can enter a root

If $xy$ is tight, let $A,B$ be the parts of its five common neighbors, with $|A|=2$ and $|B|=3$. A shared-tip edge has the form $ab$ with $a\in A,b\in B$. In $N(x)$ the neighbors of $a$ already include $y$ and all three members of $B$. Because the book number is at most five, at most one further neighbor of $a$ can lie in $N(x)$. No other tip is adjacent to both $a,b$. Consequently $x$ has degree at most two in $G[N(a)\cap N(b)]$, and so does $y$. They are adjacent. The vertices of degree at most two in a $K_{2,3}$ form an independent set. Therefore $ab$ cannot be tight. This excludes two opposite tight edges of a four-clique.

Fix $xy\in T$. A page incidence observed at $x$ is represented by a tight edge in $G[N(x)]$, and likewise for $y$. Those edges cannot meet either $x$ or $y$ by the matching property. An edge appearing in both links would join two shared tips, which was just excluded. Their union is a matching. Its two portions may use the five shared tips collectively only once each. The private neighbors of $x$ and $y$ are disjoint because $xy$ has exactly five common neighbors. Edges between the private sets are unrestricted and never supply an incidence at $x$ or $y$.

## The signature is the same at demand and supply

Consider the observation of a tight edge $ab$ by $p$. In the full link $L=G[N(p)]$, use the adjacent distinguished vertices $a,b$. Their common neighbors $C$ in $L$ are precisely the neighbors of $p$ in the $K_{2,3}$ rim of $ab$. They form an independent set of size two or three. Write $U=N_L(a)\setminus(C\cup\{b\})$ and $V=N_L(b)\setminus(C\cup\{a\})$. Since the spokes $pa,pb$ each have at most five pages, $|U|,|V|\le4-|C|$.

The signature keeps the sizes and internal edges of $U,V$ and the contacts from the common set $C$ to each. It allows independent relabeling within each private set, one simultaneous permutation of $C$, and exchange of $a,b$. It omits all edges between $U$ and $V$. At the demand side, the complete closed star of $a$ determines $U,C$, their internal edges and their mutual contacts. The star of $b$ supplies the other side with the same actual $C$. At the supply side, the full star of $p$ determines the two rooted partial stars directly in $L$. Thus the same incidence receives the same signature and weight on both sides. Arbitrary vertices outside these stars and unknown edges between the private sets cannot affect it.

## Finite inequality

The [independent checker](check.cpp) builds the forced graph for each catalogue pair in one labelled 17-vertex array. It identifies both roots, five shared tips and up to five private vertices on each side. It chooses the five demand signatures by observing the central edge at each tip in turn. It chooses candidate supplies by looking at every edge in the two root links, deleting the peer endpoint and all shared-tip edges. For each such edge it reconstructs the signature in the actual observing link using the same graph-theoretic definition. Root labels are preserved before each signature is canonicalized. Signatures outside the exact demand support cannot arise from actual tight page incidences.

The checker recovered 712 adjacent-tight rows from the 100,119 predecessor records by direct spoke four-clique counts. It kept 98,321 rows of endpoint degrees eleven with no additional incident tight edge, then independently verified the four predecessor Hall reductions before removing their rows. The 98,317 remaining rows contain 10,479 site encodings and produce precisely 92 signatures. Their lexicographic ordering agrees with the indexed potential. The admissible supply graph on the fifteen tip and private slots has at most eighteen candidate edges. A recursive vertex-matching search either leaves the least available vertex unmatched or matches it to one available neighbor. It computes each maximum on the full union of the two links with a single vertex-use mask. It uses integer arithmetic, independently of the producer’s signature tables, floating-point pricing and decomposition by shared-tip masks.

For a row $r$, write $D(r)$ for the sum of its five demand weights and $M(r)$ for the maximum supply weight of a matching in the candidate graph. With the [integer potential](exact.json), whose entries range from 0 to 36, every row satisfies $D(r)-M(r)\ge36$. The minimum is attained in 122 rows, the first having original ID 3099. For the preliminary potential of scale 10,000 the minimum is 9,999, attained in six rows starting at 5117. The exact scale-36 vector also equals the preliminary vector rescaled and rounded to the nearest integer entry by entry.

## Cuts, disjoint incidences and density

Use one vertex for every tight edge and one sink for unmatched observers. For each incidence $(e,p)$ make a unit-capacity arc from $e$ to the unique tight edge whose endpoint is $p$, or to the sink if $p$ is unmatched. Retain distinct arcs and their actual observers when endpoints coincide after contraction.

Fix $S\subseteq T$. On each $f\in S$, the incoming incidences whose origin lies in $S$ arise from a submatching of its candidate graph. Their total weight is at most $M(f)$. Every internal incidence of $S$ contributes the same weight to its originating demand and this incoming sum. Subtracting cancels it, leaving total outgoing weight at least

$$
\sum_{f\in S} (D(f)-M(f))\ge 36|S|.
$$

Each arc has weight at most 36. Hence at least $|S|$ distinct arcs leave $S$. Add a supersource with unit arcs to all tight edges. For any cut its source side contains some $S\subseteq T$, so its capacity is at least $|T\setminus S|+|S|=|T|$. Integral maximum flow gives $|T|$ incidence-disjoint directed paths to the sink after removing cycles. Each begins at a different tight edge.

An unmatched observer $p$ can receive at most $\lfloor d(p)/2\rfloor\le5$ final arcs because the observed tight edges have disjoint endpoints in $N(p)$. Writing $U$ for the unmatched vertices, the $|T|$ final arcs therefore give $5|U|\ge|T|$ and $\sum_{p\in U}d(p)\ge2|T|$. The relations $|V(G)|=2|T|+|U|$ and $2|E(G)|=22|T|+\sum_{p\in U}d(p)$ give the two stated inequalities.

## Replay

With Python 3.10 or later, a C++20 compiler and the research repository’s high-codegree directory supplied as `high`, run the command below in this directory. The [driver](check.py) regenerates the earlier matching catalogue using its checked source, rechecks the four tight Hall exclusions, and verifies the exact minima.

```sh
python3 -B check.py --tight-root "$high/tight-edge-matching" \
  --exclusions "$high/four-clique-diamonds/certificates/tight-exclusions.json" \
  --weights preliminary.json exact.json --minimum 9999 36 --signatures signatures.json
```

For a shorter replay, replace `--tight-root "$high/tight-edge-matching"` with `--survivors /path/to/survivors.json` pointing to the sorted 100,119-row output. The finite input is a necessary-condition catalogue. Each cut uses only the incidences that can actually occur in $G$.
