# Four-clique density in every subgraph

Use the hypotheses of the [endpoint theorem](README.md). Write $k_j(F)$ for the number of $j$-cliques in a graph $F$.

Let $H\subseteq G$. Every edge of $H$ has $c_H(e)\le6$. An edge $vy$ with $c_H(vy)=6$ retains all six four-cliques it had in $G$. Its five pages and their six $K_{3,2}$ edges all survive, since each occurs in a retained clique. Thus $T_H\subseteq T$ is a matching.

Fix an endpoint $v$ of $vy\in T_H$. Work in the link $L=H[N_H(v)]$ using the edges of $H$. The number of triangles of $L$ at a vertex $u$ is $c_H(vu)$, and its degree is the number of pages of $vu$, at most five. Write $A,B$ for the three- and two-vertex parts of the neighborhood of $y$ in $L$. Call the other link vertices outside $\{y\}\cup A\cup B$ private.

A vertex $b\in B$ sees $y$ and all three vertices of $A$. It has at most one private neighbor. Its triangles in $L$ consist of the three through $y$ and triangles with one vertex of $A$ and one private vertex. Since $vb$ is outside the matching $T_H$, there are at most two of the latter. The two vertices of $B$ supply at most four such triangles altogether.

Each $a\in A$ lies in two link triangles with $y$, and it has at most two private neighbors. It can therefore lie in at most one triangle with two private vertices. Counting also the triangles just counted at $B$ gives

$$
\sum_{a\in A} c_H(va)\le 2|A|+|A|+2|B|=13.
$$

These three spokes have total at least two below the allowance of five per edge. The edge $vy$ exceeds that allowance by one. All other spokes at $v$ lie in at most five cliques. Hence $\sum_{e\ni v}c_H(e)\le5d_H(v)-1$. At a vertex outside the matching endpoints the bound is $5d_H(v)$. Summing over vertices counts the six edges of each four-clique twice and counts each matching edge's two endpoints. Dividing by two proves $6k_4(H)+|T_H|\le5|E(H)|$.

This argument uses the matching and common-neighbor structure directly. It applies also when deletion has reduced the degree of a tight endpoint below eleven in $H$. The existence of an isolated tight edge with both endpoints of degree eleven in a minimal counterexample remains open.

### The stronger coefficient

In fact a tight endpoint $v$ contributes a deficit of at least three, and a tight endpoint of degree eleven contributes at least four. Put $p=d_H(v)-6$, so $0\le p\le5$. Let $S$ count link triangles with one vertex in each of $A,B$ and the private set, let $R$ count vertices of $A$ with two adjacent private neighbors, and let $J$ count triangles on private vertices. Thus $S\le4$, $R\le3$, and $L$ has exactly $6+S+R+J$ triangles. Define

$$
D=5d_H(v)-3k_3(L),\qquad D_P=\sum_{u\text{ private}}(5-c_H(vu)).
$$

Each summand in $D_P$ is nonnegative. The contribution to the deficit from $y$ is $-1$, from $B$ it is $4-S$, and from $A$ it is $9-S-R$. Therefore $D=12-2S-R+D_P$. If $D\le2$, then $S=4$ and $R\ge2$. Each vertex of $B$ consequently meets a private vertex adjacent to exactly two vertices of $A$. Moreover $D\equiv5(6+p)\pmod3$, and we already know $D\ge1$.

- For $p=0,3$ the congruence excludes $D=1,2$. For $p=1$ we have $R=0$.
- For $p=2$ we would have $D=1$ and $R=3$. Every vertex of $A$ would then meet both private vertices, contrary to the requirement of exactly two $A$ contacts at each private neighbor of $B$.
- For $p=4$ we would have $D=2$, hence $k_3(L)=16$ and $J=6-R\ge3$. If the two private neighbors of $B$ are distinct, each has private degree at most two and belongs to at most one private triangle. Deleting them leaves two vertices, giving $J\le2$. If the neighbors coincide, their common vertex has private degree at most one. Deleting it leaves three vertices, giving $J\le1$.
- For $p=5$ we would have $D=1$, hence $R=3$, $k_3(L)=18$ and $J=5$. Distinct private neighbors of $B$ leave three vertices after deletion and give $J\le1+1+1=3$. A common private neighbor leaves four vertices and gives $J\le4$.

This proves $D\ge3$. At degree eleven the congruence gives $D\ge4$. Summing the endpoint deficits now yields

$$
6k_4(H)+3|T_H|\le5|E(H)|,\qquad 6k_4(G)+4|T|\le5|E(G)|.
$$

For the second inequality we use the endpoint-degree theorem. The argument for the first inequality uses only the maximum degree, book and earlier matching and common-graph restrictions.

## Keeping the weight on each original tight edge

We can charge the same deficit of three at $v$ whenever the original tight edge $vy$ belongs to $H$. To maximize the triangles at $v$ for a fixed neighbor set $N_H(v)$, use the larger link $G[N_H(v)]$. Let $a,b$ be the numbers of the original three- and two-vertex parts retained. In this larger link there are $ab$ triangles through $y$. Other vertices still belong to at most five triangles by the ambient matching theorem. If $ab=6$, the preceding proof applies to the larger link. If $ab\le2$, the deficit of $y$ alone suffices. If $ab=3$, the three retained vertices of the first part have each lost a triangle through $y$ and the omitted vertex of the second part. If $ab=4$, each of the two retained vertices of the second part has lost a triangle through $y$ and the omitted vertex of the first part. In both cases the total deficit is at least three. The deficit can only increase on returning to the link in $H$.

## A local extremal lemma

**Lemma.** Let $L$ have $n\le11$ vertices and maximum degree at most five. If each vertex lies in at most five triangles, then $5k_3(L)\le8n$.

Write $t(x)$ for the number of triangles containing $x$. A vertex $x$ with $t(x)=5$ has degree at least four. If its degree is four, its neighbors induce a diamond. The two adjacent vertices of degree three in that diamond already lie in five triangles in the closed neighborhood of $x$. The other two diamond vertices each lie in three triangles there and have room for at most two more neighbors. Each further triangle through either outer vertex must use two new neighbors, since the central diamond vertices are saturated and the link of $x$ is given. Thus both outer vertices lie in at most four triangles of $L$.

If every vertex lay in five triangles, a nonempty $L$ would therefore be 5-regular. Its order would be even by degree counting and divisible by three by triangle counting. The only possible order at most eleven is six. The resulting complete graph has ten triangles per vertex. The case of equality in $3k_3(L)\le5n$ is thus impossible for $n>0$.

Checking $n=1,\ldots,11$ in $3k_3(L)\le5n-1$ leaves only two possible violations of the lemma. They have orders eight and eleven and respectively 13 and 18 triangles. In both, exactly one vertex $w$ has four triangles and every other vertex has five. The diamond argument forces every other vertex to have degree five. At order eight parity forces $w$ to have degree five also. Each of its five neighbors must have at least two neighbors inside this five-set, since it can meet only $w$ and two other vertices outside. Thus $w$ too lies in at least five triangles.

At order eleven parity forces $d(w)=4$. Let $Q$ be its four neighbors, which induce four edges, and let $P$ be the other six vertices. Denote by $U$ the number of triangles inside $Q$, hence $U=0$ for a four-cycle and $U=1$ for a paw (a triangle with one pendant edge). Exactly eight edges join $Q$ to $P$, by counting degrees on $Q$. The graph of missing edges on $P$, denoted $F$, has four edges. For $x\in P$ its number $f_x$ of neighbors in $F$ equals its number of neighbors in $Q$, since its degree in $L$ is five. The graph $F$ has no isolated vertex: such a vertex would see five private neighbors spanning at least six edges. Its six degrees are positive with sum eight. Thus it is triangle-free, since a triangle would require three of these degrees to be at least two.

Put $C=\sum_{x\in P}\binom{f_x}{2}$. By inclusion–exclusion on the four missing edges in the twenty triples of $P$, there are $4+C$ triangles on $P$. Write $S_1,S_2$ for the numbers of triangles meeting $Q$ in two and in one vertices, respectively, and otherwise lying in $P$. The counts of all triangles and of triangle incidences at $Q$ give

$$
18=4+U+S_1+S_2+4+C,\qquad 20=8+3U+2S_1+S_2.
$$

Subtracting gives $S_1=2+C-2U$. But $S_1\le C$, so $Q$ is a paw and the $Q$-neighbors of each private vertex form a clique.

Write $c$ for the degree-three vertex of the paw, $z$ for its pendant vertex, and $i,j$ for the other two. Their private contact counts are respectively $1,3,2,2$. The vertex $c$ has four triangles with no private vertex. Its last triangle uses its sole private neighbor and one other paw vertex. That private neighbor has exactly two contacts in $Q$, since those contacts form a clique. Consequently the six positive degrees $f_x$ are $2,2,1,1,1,1$, giving $C=2$, $S_1=2$ and $S_2=5$. This last count attains $\binom{1}{2}+\binom{3}{2}+2\binom{2}{2}=5$, so the private neighbors of every paw vertex form a clique as well. Each paw vertex now belongs to exactly one of the two $S_1$ triangles: this follows by subtracting its triangles at $w$, inside the paw, and at two private neighbors from five. Thus the two vertices with $f_x=2$ give a perfect matching of the paw by their pairs of contacts.

In particular $z$ has private neighbors including two leaves $x$ of $F$, each with unique paw contact $z$. For any leaf $x$ of $F$, write $y$ for its $F$-neighbor, $q$ for its sole paw contact and $r_q$ for the private degree of $q$. Among the four private neighbors of $x$ there are $2+f_y$ edges, since exactly $4-f_y$ of the missing edges remain after removing $x,y$. Its other triangles number $r_q-1$, as the private contacts of $q$ form a clique. Thus $r_q=4-f_y$. Taking a leaf attached to $z$ gives $f_y=1$. Applying the same formula to $y$ gives its unique paw contact private degree three as well, so it too is attached to $z$. This contradicts $xy\in F$, because the private neighbors of $z$ form a clique. This proves the lemma. [Independent finite reconstruction](review/single-deficit/README.md)

## The density bound

Let $T$ be the tight edges of $G$, $m(H)=|E(H)|$, and $s(H)=|E(H)\cap T|$. At a vertex $v$ of $H$ with no retained tight edge, its link meets the hypotheses of the lemma, since a vertex in six link triangles would give a retained tight edge. Write $d=d_H(v)$ and $t=k_3(H[N_H(v)])$. At either endpoint of a retained tight edge, we proved $D=5d-3t\ge3$. Thus

$$
3(8d-5t)=5D-d\ge15-11=4.
$$

The integer $8d-5t$ is at least two. In $G$ itself a tight endpoint has $d=11$, so the same quantity, congruent to three modulo five, is at least three. Summing $5t\le8d$ with these savings over the $2s(H)$ endpoints, and counting each four-clique at four vertices, proves

$$
5k_4(H)+s(H)\le4m(H),\qquad
10k_4(G)+3|T|\le8m(G).
$$

There is a capacitated assignment interpretation. Give each four-clique five tokens, each eligible for assignment to any of the six edges of that clique. Give each edge in $T$ three slots and each remaining edge four. For any family of tokens let $H$ be the union of their parent cliques. Its edges supply $4m(H)-s(H)$ slots, at least $5k_4(H)$, which bounds the size of the family. Hall’s theorem assigns all tokens to distinct slots. A clique may use several slots on the same edge.
