# Independent review of the four-clique charge inequality

**Verdict.** The proposed bound passes for every subgraph, including noninduced subgraphs. It admits the stronger hereditary bound

$$
6k_4(H)+3|E(H)\cap T_G|\le 5|E(H)|,
$$

where $T_G$ is the matching of six-clique edges of the ambient edge-minimal counterexample of maximum degree eleven and book number at most five. This retains the charge even if a surviving edge from $T_G$ loses cliques. The proof needs no new finite computation. The review was non-blind and agent-assisted. Formal verification is ⬜ None.

## Endpoint deficit

Write $c_H(e)$ for the number of four-cliques containing $e$. For any endpoint $v$, the sum of $c_H(vw)$ over its incident edges is three times the number of triangles in its link. If $c_H(vy)=6$, all six ambient cliques must survive. Every vertex and edge of the ambient $K_{3,2}$ on its five pages lies in one of these cliques, so this page graph survives exactly. Every edge sharing an endpoint with $vy$ has clique count at most five by the matching theorem.

Denote the three-page part by $A$ and the two-page part by $B$. Write $P$ for the private vertices of the link of $v$, and let $p=|P|=d_H(v)-6\le5$. The link has maximum degree five. Each $b\in B$ has at most one private neighbor. Let $s_b$ count the $A$–private edges in its neighborhood; then $c_H(vb)=3+s_b\le5$. Let $S=\sum_b s_b\le4$. Each $a\in A$ has at most two private neighbors. Let $R\le3$ count the vertices $a$ whose private neighbors include an adjacent pair. The sum of counts on the three $A$ spokes is $6+S+R\le13$. This verifies the proposed $+1$ argument.

Let $D=5d_H(v)-\sum_wc_H(vw)$ and $D_P=\sum_{x\in P}(5-c_H(vx))\ge0$. Counting the page spokes, the root spoke and the private spokes gives

$$
D=12-2S-R+D_P,\qquad t(L)=6+S+R+t(L[P]).
$$

Thus $D\ge1$. Suppose $D\le2$. Then $S=4$, $R\ge2$ and each $b$ has a private neighbor meeting two vertices of $A$. If these two private neighbors are distinct, both have private degree at most two. If they coincide, the common neighbor has private degree at most one. Since $D\equiv5(6+p)\pmod3$, it remains to consider four values of $p$.

- For $p=1$, $R=0$. For $p=2$, the congruence gives $D=1$ and hence $R=3$. All three vertices of $A$ would meet both private vertices, giving $s_b=3$.
- For $p=4$, $D=2$ requires 16 link triangles and at least three private triangles. For $p=5$, $D=1$ requires 18 link triangles and at least five private triangles. With distinct private neighbors of the two $B$ vertices, deleting those two costs at most one private triangle apiece and leaves at most $\binom{p-2}{3}$ triangles. With a common private neighbor, deleting it costs no private triangle and leaves at most $\binom{p-1}{3}$. Both bounds contradict the required number for each value of $p$.

Consequently every endpoint of an edge in $T_H$ has $D\ge3$. Together with congruence and the direct case $p=0$, the lower bounds for degrees 6 through 11 are respectively **12, 5, 4, 3, 5, 4**.

## Retaining the charge after deleting cliques

Fix $vy\in E(H)\cap T_G$. In the link of $v$, restore every ambient edge between vertices of $N_H(v)$. This preserves the vertex set and can only increase the triangle count. If $a$ of the original three $A$ pages and $b$ of the two $B$ pages remain, $y$ lies in exactly $ab$ triangles in the restored link. All other counts are at most five, by ambient monotonicity and the matching property.

For $ab=6$ the preceding proof applies to the restored link. For $ab\le2$, the root spoke alone supplies deficit three. For $ab=3$, one $B$ is missing. For each of the three retained $A$ vertices, the missing triangle with $y$ and the absent $B$ drops its count at least one below its ambient bound of five. For $ab=4$, one $A$ is missing, so both retained $B$ vertices lose a triangle. The two deficits together with the one on the root spoke give three. These are all possibilities. Thus every endpoint of $E(H)\cap T_G$ has deficit at least three. Every other vertex has nonnegative deficit. Summing counts each edge twice and each four-clique twelve times, proving the displayed hereditary inequality.

There is an integral allocation consequence. Give every four-clique six units, assignable to its six constituent edges with repeats allowed, and give a tight ambient edge capacity two and every other edge capacity five. For any family of four-cliques, take the union of its edge sets as $H$. The hereditary inequality gives at least six times the size of the family in neighboring capacity. Hall's theorem with copied vertices gives the allocation.

For $H=G$, the known endpoint-degree census permits only $(9,11),(10,11),(11,11)$. It gives the stronger weights $7,9,8$, respectively, in $12k_4(G)+\sum_{vy\in T_G}(D_v+D_y)\le10|E(G)|$ when $D_v,D_y$ there denote the tabulated lower bounds. Arbitrary subgraphs can retain a tight edge with degree six at both ends by keeping just its five-page core.

## Combining with the separate non-tight link bound

Suppose the accompanying non-tight link theorem gives $5t(L)\le8d$ when $d\le11$, the link has maximum degree five and no vertex lies in six link triangles. For every endpoint of $E(H)\cap T_G$ the hereditary estimate above yields

$$
3(8d-5t(L))=5D-d\ge15-11=4.
$$

The left parenthesis is an integer, so its value is at least two. All other vertices have a non-tight link and contribute nonnegative slack. Summing counts four link triangles per four-clique and gives

$$
5k_4(H)+|E(H)\cap T_G|\le4|E(H)|.
$$

Therefore five distinguishable tokens of each four-clique can be assigned to its constituent edges subject to capacity three on $T_G$ and four elsewhere. Several tokens of a clique can use the same incident edge. The Hall inequalities follow on the edge union of any family of cliques.

For $G$ itself, if the separate 1,086-case endpoint exclusion establishes that both ends of every tight edge have degree eleven, the table gives $t(L)\le17$ and slack $8\cdot11-5\cdot17=3$ at both ends. Consequently $10k_4(G)+3|T_G|\le8|E(G)|$. This last coefficient uses the exclusion of degree pair $(9,11)$, whose two tabulated slacks would otherwise sum to only five. This review verified the combination and arithmetic; the 1,086-case certificate and the non-tight link theorem have their own verification records.

## Sharpness and reproducibility

The degree-nine endpoint penalty three is attained under the local structural hypotheses. Take $P=\{i,j,k\}$ inducing a triangle. Give the three $A$ vertices the private neighbor sets $\{i,j\},\{i,k\},\{j,k\}$ and give the two $B$ vertices the singleton sets $\{i\},\{j\}$. In addition use the required $y$–page and $A$–$B$ edges. The link has 14 triangles, giving $5\cdot9-3\cdot14=3$. Joining two copies at opposite endpoints of the same five-page interface, keeping their private triples disjoint and taking no cross edges, attains this local penalty at both endpoints in a graph with book five and only one tight edge. It has 45 edges and 22 four-cliques; its global inequality is strict. Global sharpness with a tight edge remains unverified.

The auxiliary [Python census](charge-enumerate.py) tests the local table directly. It accounts for all labeled private graphs by marking every member of each permutation orbit and confirming all masks were reached. It tries all multisets of possible private-neighbor rows for the freely permutable $A$ and $B$ vertices. It reconstructs the full link and counts triangles from common neighbors of each adjacent pair. The [six extremal links](charge-extremal-links.json) witness all six local table entries. A [separate C++ count](charge-check.cpp) enumerates the same domains using the decomposition of triangle counts. Both implementations were written by the reviewer.

```sh
python3 -B charge-enumerate.py
c++ -std=c++20 -O3 charge-check.cpp -o /tmp/tuza-charge-audit
/tmp/tuza-charge-audit
```
