# A small subquartic double-star link is WKE

**Independently reviewed partial lemma. Formal verification is ⬜ None.** The proof below uses a finite positive-certificate calculation. It does not settle Tuza's conjecture. No claim of novelty is made for the lemma.

Let $L$ be a finite simple graph with at most eleven vertices, minimum degree at least two and maximum degree at most four. Suppose adjacent vertices $a,b$ each have degree four, have no common neighbor, and their six other neighbors form an independent set. Then $L$ is weak König–Egerváry (WKE): there are a matching $M$ and a vertex set $Q$ with

$$
|Q|\leq |M|,\qquad E(L-Q)\subseteq M.
$$

The six neighbors must be **pairwise independent**, including between the two three-vertex sides. The two anchors have exactly their four stated neighbors. The at most three remaining vertices may have arbitrary mutual edges and arbitrary contacts to the six leaves, subject only to the degree bounds.

## Exhaustion of the possible graphs

Label the anchors $0,1$, their other neighbors $2,3,4$ and $5,6,7$, and the remaining vertices $8,\ldots,7+k$, where $0\leq k\leq3$. All seven edges of the induced double-star are fixed. The anchor degrees and leaf independence mean every unspecified edge either joins a leaf to a remaining vertex or joins two remaining vertices.

Minimum degree two requires each leaf to have a nonempty contact set in the remaining $k$ vertices. For each side, permute its three leaf labels so the corresponding contact masks are in nondecreasing order. This changes neither the WKE property nor the set of possible graphs up to these leaf permutations. Remaining vertices are kept labeled; every graph on them is enumerated.

The case $k=0$ violates the leaf minimum degree. For $k=1$ the unique remaining vertex would join all six leaves, violating maximum degree four. The nontrivial completion counts are:

| Remaining vertices | Attachment representatives before degree tests | Valid representatives | Labeled completions represented |
|---|---:|---:|---:|
| 1 | 1 | 0 | 0 |
| 2 | 200 | 33 | 280 |
| 3 | 56,448 | 5,938 | 115,575 |

The [checker](verify.py) generates every representative directly from these contact masks and remaining-vertex edge masks. It discards exactly the graphs violating minimum degree two or maximum degree four. For each of the 5,971 valid representatives, it constructs and directly checks a WKE certificate. All certificates pass. The [recorded output](results.json) includes the counts and a digest of the canonical certificate records.

The certificate search is matching-first. It constructs a maximum matching, then seeks a vertex cover of the graph with those matching edges removed, using a vertex-versus-all-neighbors branching rule. In every case the first maximum matching supplies a certificate; the fallback enumeration of other matchings is unused. The final check verifies matching disjointness, graph-edge membership, $|Q|\leq|M|$, and coverage of every edge outside $M$.

This exhausts all graphs satisfying the stated hypotheses, proving the lemma by finite calculation. It uses no graph generator or external matching library.

## Consequence for sparse codegree-four pairs

Let $G$ have maximum degree at most eleven and maximum triangle codegree four, and suppose $G$ has no edge reduction in Puleo's framework. Let $uv$ have four common neighbors, and choose a common vertex $c$ that is isolated in the graph induced by those four vertices and satisfies

$$
|N(u)\cap N(c)|=|N(v)\cap N(c)|=4.
$$

Define disjoint three-vertex sets

$$
A=(N(u)\cap N(c))\setminus\{v\},\qquad
B=(N(v)\cap N(c))\setminus\{u\}.
$$

Then $G[A\cup B]$ has an edge. Isolation of $c$ among the four common vertices ensures $A\cap B=\varnothing$ and excludes extra anchor-to-leaf edges. If $G[A\cup B]$ had no edge, the component of $G[N(c)]$ containing $u,v$ would satisfy the lemma: its anchors $u,v$ are adjacent and have degree exactly four, their six other neighbors are distinct and independent, and it has at most eleven vertices. Every link vertex has degree at least two, because an ambient edge in zero or one triangles already gives an edge reduction. The lemma therefore makes this component WKE, which gives an edge reduction at $c$, a contradiction. Other link components at $c$ are irrelevant. The four-common graph may have edges away from $c$; thus this conclusion also applies to its isolated vertices in the one-edge and three-vertex-path-plus-isolate cases.

If $A$ and $B$ are separately independent, an edge of $G[A,B]$ is therefore necessary. In particular this holds when $uv$ was chosen among maximum-codegree edges to maximize the number of common-neighbor edges and that maximum is zero. In that case every codegree-four common neighborhood is independent, including the common neighborhoods of $uc$ and $vc$, so each of $A,B$ is independent. Thus an edge between the two private contact triples is forced.

The consequence uses the known WKE-component edge reduction, not a new definition of reducibility. See [Puleo, *Tuza's conjecture for graphs with maximum average degree less than 7*, Definitions 4.1–4.2, Lemmas 4.3–4.4](https://doi.org/10.1016/j.ejc.2015.03.006), also restated in [Kandasamy, §2](https://arxiv.org/html/2610.15269v1#S2).

For the [two-endpoint spoke obstruction](../independent-common/README.md), three of the shared common vertices satisfy the displayed $(4,4)$ condition. In its induced completion the contact triples have no cross edges. Hence that induced neighborhood cannot extend to an ambient graph satisfying the bounds and having no one-center edge reduction. A viable extension would need new private-side cross edges; these create additional triangles which the earlier spoke-only obstruction does not cover.

## Reproduction

From the repository root, with Python 3 and the standard library:

```sh
python3 topics/tuza/double-star-link/verify.py
python3 topics/tuza/double-star-link/verify.py --output /tmp/double-star-link.json
```

The agent-assisted review checked the finite exhaustion and the ambient link argument.

An independent labelled-enumeration review checked all 115,855 possible completions by removing matching edges and branching on the endpoints of uncovered edges. [Review and replay](review/README.md)
