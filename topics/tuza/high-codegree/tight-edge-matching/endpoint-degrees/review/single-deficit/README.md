# Review of the link triangle bound

Let $L$ be a finite simple graph with at most eleven vertices and maximum degree at most five. Suppose the number $t(x)$ of triangles containing each vertex $x$ is at most five. I independently verified that $5k_3(L)\leq 8|V(L)|$. This non-blind agent-assisted review uses a small finite check for the order-eleven case.

**The diamond.** If $t(x)=5$ and $x$ has degree four, its neighbors induce a diamond. Denote the degree-three vertices of the diamond by $a,b$, and the nonadjacent vertices by $c,d$. Vertex $a$ already lies in five triangles on $x,a,b,c,d$, as does $b$. At $c$ the neighbors $x,a,b$ give three triangles. There are at most two other neighbors of $c$. None can join $x$, whose four neighbors are fixed, or join $a$ or $b$, which would give that diamond center a sixth triangle. Only the pair of new neighbors can give an additional triangle through $c$. Hence $t(c)\leq4$ and $t(d)\leq4$. This forces two distinct deficient vertices. A vertex in five triangles cannot have degree at most three.

**All vertices at five.** In a nonempty graph with $t(x)=5$ throughout, the preceding argument forces every degree to equal five. The order $n$ must be even by the handshaking identity, and divisible by three since $3k_3=5n$. Among the positive orders at most eleven, only $n=6$ is possible. The five-regular graph on six vertices is $K_6$, with ten triangles at every vertex.

**One vertex at four and all others at five.** Again, a nonexceptional vertex must have degree five because a degree-four nonexceptional vertex would force two deficient vertices. The exceptional vertex $w$ has degree four or five. At order eight parity gives degree five, so the graph is five-regular. A neighbor of $w$ has at most two neighbors outside $N[w]$ and must therefore have at least two neighbors in $N(w)$. Thus the five vertices of $N(w)$ span at least five edges, contradicting $t(w)=4$.

At order eleven parity gives $d(w)=4$. The four edges of its induced neighbor graph form a four-cycle or a paw (the complement has two disjoint or two incident edges). Label $w$ as 0, its four neighbors as 1 through 4, and the other six vertices as 5 through 10. For each fixed neighbor graph, the row recording the outside neighbors of $i$ has prescribed weight $4-d_{N(w)}(i)$. I enumerated all four such rows and kept incidence matrices with six sorted column masks, since outside vertices may be relabelled freely. For every retained matrix I checked every labelled graph on the six outside vertices with degree sequence $5$ minus its column weights. I joined the matrix and the two fixed parts, recomputed the eleven triangle counts directly, and tested the profile $(4,5,\ldots,5)$. Repeated column masks are allowed and all labelled outside graphs are tested.

| Shape of the four-neighbor graph | Labelled incidence matrices | Sorted matrices | Degree-compatible extensions | Extensions with the profile |
|---|---:|---:|---:|---:|
| Four-cycle | 50,625 | 132 | 687 | 0 |
| Paw | 27,000 | 78 | 483 | 0 |

The order-by-order integer check uses $3k_3=\sum_x t(x)\le5n$. For $n=1,\dots,11$, the values of $\lfloor8n/5\rfloor$ are $1,3,4,6,8,9,11,12,14,16,17$. The only pairs $(n,k_3)$ exceeding these values while respecting $3k_3\le5n$ are $(3,5),(6,10),(8,13),(9,15),(11,18)$. The cases of orders three, six and nine require all vertices at five. Orders eight and eleven require the single deficient vertex. The empty graph also satisfies the bound.

**Hereditary density transfer.** In a subgraph $H$ of a putative edge-minimal counterexample of maximum degree eleven and book number five, a vertex $v$ outside the endpoints of the retained matching $T_H$ has $L=H[N_H(v)]$ as above. Thus $8d_H(v)-5k_3(L)\geq0$. At an endpoint of $T_H$ apply the separately proved bound $5d_H(v)-3k_3(L)\geq3$ and integrality. Its degree is in the range 6 through 11, where $8d_H(v)-5k_3(L)$ is respectively at least $3,6,4,2,5,3$. The $2|T_H|$ endpoints each contribute at least two. Summing and using $\sum_v k_3(H[N_H(v)])=4k_4(H)$ gives $5k_4(H)+|T_H|\leq4|E(H)|$. In the full graph each tight endpoint has degree eleven, and the same sum gives $10k_4(G)+3|T|\leq8|E(G)|$.

[Independent extension checker](check.py) · [Recorded counts](result.json)

```sh
python3 -B check.py
```
