# Review of saturated cut incidences

Let $T$ be the matching of tight edges. An incidence $(e,p)$ consists of a tight edge $e=xy$ and a common neighbor $p$ of its ends. Orient the incidence from $e$ to $p$. If $L=G[N(p)]$ and $C=N_L(x)\cap N_L(y)$, the $x$ side of the recorded signature specifies $b_x$ neighbors of $x$ private to that side. Its complete neighbor set in $L$ consists of $y$, the $|C|$ shared neighbors and the $b_x$ private neighbors. The book size of $px$ is therefore $1+|C|+b_x$, and the same formula holds on the $y$ side.

Direct comparison of the 92 labelled entries of each vector and the agreed signature order gives the following.

| Vector | Positive families | Families with $|C|=2,3$ respectively | Maximum | Matched-pair surplus |
| --- | ---: | --- | ---: | ---: |
| saturated-w6 | 15 | 8, 7 | 6 | 1 |
| saturated-half-w8 | 24 | 17, 7 | 8 | 4 |

In all positive entries $b_x=b_y=4-|C|$. Thus both observer spokes lie in exactly five triangles. The tight edge itself also lies in exactly five triangles, so all three edges of the triangle are saturated at the book bound. The 15-family support is a subset of the 24-family support. The surplus values are separate inputs from the exhaustive matched-pair verification; this review checks the interpretation and inference.

For a nonempty $S\subseteq T$, sum the matched-pair surplus over its edges. Matching disjointness counts each vertex of $V(S)$ exactly once on the incoming side. An incidence from $S$ to $V(S)$ appears once on each side and cancels. The sum becomes the weight sent from $S$ to pages outside $V(S)$ minus the weight sent from $T\setminus S$ to $V(S)$. The latter weight is nonnegative. The outgoing cut therefore has at least $|S|$ units for the first vector, or $4|S|$ units for the second. Dividing by the respective maximum weight and rounding up gives at least $\lceil |S|/6\rceil$ or $\lceil |S|/2\rceil$ positive incidences. Distinct incidences specify distinct triangles because no triangle contains two edges of a matching. The pages themselves need not be distinct, and for a proper subset they may be endpoints of edges of $T\setminus S$.

The question of how many tight edges a single unmatched page can see is separate. The [explicit 25-vertex graph](../unmatched/five-tight-structural-example.json) realizes five under the structural bounds alone. It has maximum degree eleven, book sizes two through five, and exactly five edges in six four-cliques. They form a matching with all endpoints of degree eleven and each common graph is $K_{2,3}$. They have total weight 50 in the scale-36 vector at observer 10. Their existence in this graph gives no counterexample to Tuza or its edge-minimality consequences. The [unmatched-weight proof](../unmatched/README.md) covers actual edge-minimal counterexamples.
