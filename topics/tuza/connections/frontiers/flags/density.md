# Pairing many neighborhoods at once

**Companion partial theorem, 24 December 2026.** No Lean or Rocq verification. Here all graphs are finite and simple. The simultaneous savings below improve the order in the density parameter of the single-pair estimate in [Liu and Zeng, v1, Lemma 2.4, pp. 3–4](https://arxiv.org/pdf/2610.15539v1#page=3). Their estimate is $c^3/(36n^4)$ for $c$ edges outside a triangle-independent set. We obtain $c^2/(2n^2)$. The broader [Norin–Sun cut method](https://arxiv.org/pdf/1602.04370v1#page=3) also uses disjoint neighborhoods, with a different target involving deletion to a bipartite graph.

## Simultaneous savings

Let $G$ have $n\ge1$ vertices. Partition its edges into $S,C$ so that every triangle contains at most one edge from $S$. Put $c=|C|$. We claim

$$
\tau(G)\le c-\frac{c^2}{2n^2}.
\tag{1}
$$

Assume $c>0$ and write $x=n^2/c>2$. Choose a nearest even integer $k$ to $x$, so $k\ge2$ and $|x-k|\le1$.

Repeatedly take as a class the neighborhood of a vertex of degree at least $n/k$ in the graph of the remaining $S$ edges on the remaining vertices. Remove the class and stop when no such vertex exists. Each of the resulting $m$ classes is independent in $G$, since an edge between two of these neighbors would make a triangle with two $S$ edges. Write $W$ for the remaining vertices and $r=k-m$. Then

$$
|W|\le nr/k,\qquad e_S(W)\le n^2r/(2k^2).
$$

When $r>0$, assign each vertex of $W$ independently and uniformly to one of $r$ new classes. Allow empty classes. Pair all $k$ classes by a uniform random perfect matching. Retain all $S$ edges except those internal to a single class. Also retain every $C$ edge whose ends lie in paired classes. These retained edges form a triangle-free graph. A triangle would use two retained $C$ edges incident at the same vertex, so their other two ends would be in the same class. No retained edge joins such a pair.

The saving compared to buying all of $C$ equals the number of retained $C$ edges minus the number of purchased $S$ edges. Let $u$ be the largest possible saving divided by $c$. If $r=0$, then $W$ is empty and every $C$ edge survives with probability $1/(k-1)$. This suffices because $k-1\le x$.

For $r\ge1$, let $q=e_C(W)/c$ and $s=e_S(W)/c$. We have

$$
s\le\frac{xr}{2k^2},\qquad q+s\le\frac{xr^2}{2k^2}.
\tag{2}
$$

Every $C$ edge outside $C[W]$ has endpoints in distinct classes. A $C$ edge in $W$ has this property with probability $1-1/r$. Distinct classes are paired with probability $1/(k-1)$. Only $S$ edges in $W$ can be internal, each with probability $1/r$. Consequently

$$
u\ge\frac{1-q/r}{k-1}-\frac{s}{r}.
\tag{3}
$$

For $r=1$ or $2$, (2) gives

$$
q+(k-1)s\le\frac{xr(r+k-2)}{2k^2}\le\frac{xr}{2k}.
$$

Thus $u\ge(1-x/(2k))/(k-1)\ge1/(2x)$, since $(k-x)^2\le k$.

For $r\ge3$, use an additional cut of $W$ alone. Retain all $S$ edges except the ones internal to one side of that cut, and retain only those $C$ edges that cross the cut within $W$. The same triangle argument applies. A random cut gives $u\ge(q-s)/2$, or $q\le2u+s$. Substituting in (3) gives

$$
u\ge\frac{r-ks}{r(k-1)+2}
\ge\frac{1-x/(2k)}{k-1+2/r}.
$$

This is at least $1/(2x)$ because $(k-x)^2\le1\le k(1-2/r)$, using $k\ge4$. All cases yield (1).

## A local fractional packing consequence

Let $G$ be any simple graph and set $t=\tau(G)$, $D=2\nu^{\ast}(G)-t$. For any family of pairwise disjoint nonempty vertex sets $U_i$, put $n_i=|U_i|$ and $t_i=\tau(G[U_i])$. We claim

$$
D\ \ge\ \frac18 \sum_i \frac{t_i^2}{n_i^2}.
\tag{4}
$$

Use the first $t$ copies $B$, tail $R$, and weights $f$ from the [ranked weight comparison](ramsey.md#ranked-weights). For $0<z<1/4$, put $L=\lbrace e\in R:f(e)<z\rbrace$, $p=|R\setminus L|$ and

$$
H=\lbrace e:f(e)>1-2z\rbrace,\quad M=E(G)\setminus(L\cup H).
$$

Here $H$ and $L$ are disjoint. In the graph with edge set $L\cup M$, every triangle meets $L$ at most once by the weight condition. Start by buying all edges of $H\cup M$, at total cost $t+p$. Inside each $U_i$, replace the purchases from $M$ by the cover given by (1) on the graph of $L\cup M$ induced there. This saves at least $c_i^2/(2n_i^2)$ where $c_i=|M[U_i]|$. Each surviving triangle would use at least two restored $M$ edges sharing a vertex. They would both have been restored inside a single $U_i$, so that whole triangle would be there, impossible. Therefore

$$
p\ge\sum_i\frac{c_i^2}{2n_i^2}.
\tag{5}
$$

The initial purchases cover $G[U_i]$, hence $t_i\le c_i+h_i$ for $h_i=|H[U_i]|$. Since $t_i\le n_i^2/4$ by a cut, we obtain

$$
\frac{t_i^2}{2n_i^2}
\le\frac{c_i^2}{2n_i^2}+\frac{h_i}{4},\qquad
\sum_i\frac{t_i^2}{2n_i^2}\le p+\frac14|H|.
$$

Integration costs at most $D$. Indeed a top edge contributes $\max(2f-1,0)/16$ on the right, and a tail edge contributes $\min(f,1/4)+\max(2f-1,0)/16\le f$. Apply (2) of the [Ramsey argument](ramsey.md#ranked-weights). This proves (4).

For one set consisting of all vertices we have $D\ge t^2/(8n^2)$. For $k_{0}=\nu(G)$ we obtain Tuza's inequality when

$$
\nu^{\ast}(G)-k_{0}\le \frac{k_{0}^2}{4n^2}.
$$

In fact, a strict failure would give $2(\nu^{\ast}(G)-k_{0})>D\ge (2k_{0})^2/(8n^2)$. The criterion addresses the integral gap, which is not bounded this way in general. For instance, the four-clique has $k_{0}=1$, $\nu^{\ast}=2$, and $t=2$.

## Overlapping subgraphs

For any finite family of nonempty sets $U_i$ with weights $\lambda_i\ge0$ satisfying $\sum_{i:v\in U_i}\lambda_i\le1$ at every vertex, the corresponding bound is

$$
D\ \ge\ \frac1{32}\sum_i\frac{\lambda_i t_i^2}{n_i^2}.
\tag{6}
$$

Ignore zero weights. For each positive weight take an independent exponential random variable of rate $\lambda_i$. Assign each vertex to its incident set with least clock value, leaving it unassigned when there is no such set. At vertices with total rate less than one include an extra private clock of the missing rate. A win by this clock leaves the vertex unassigned. Let $V_i\subseteq U_i$ be the vertices assigned to $i$.

The chance that a particular incident clock wins at one vertex is its rate, because the sum of rates there is one. For two vertices in $U_i$, the sum of distinct rates in their combined competition is at most two. Therefore both choose $i$ with probability at least $\lambda_i/2$. This uses the elementary formula for independent exponential clocks, obtained by integrating the winning density $\lambda_i\exp(-s\sum_j\lambda_j)$ for $s>0$.

At each fixed threshold apply (5) with the disjoint $V_i$. Put $b_i=|M[V_i]|$. Then $\mathbb E b_i\ge\lambda_i c_i/2$, and $\mathbb E|V_i|^2\le n_i\mathbb E|V_i|=\lambda_i n_i^2$. Using Cauchy–Schwarz and assigning value zero to empty-set ratios,

$$
p\ge\sum_i\mathbb E\frac{b_i^2}{2|V_i|^2}
\ge\sum_i\frac{\lambda_i c_i^2}{8n_i^2}.
$$

A fixed edge contributes total weight at most one over sets containing both endpoints. Hence $\sum_i\lambda_i h_i\le |H|$. As before,

$$
\sum_i\frac{\lambda_i t_i^2}{8n_i^2}\le p+\frac1{16}|H|.
$$

Integration gives (6). For material on overlapped clusters this bound can use local cover lower bounds $t_i\ge\nu(G[U_i])$, which are witnessed directly by edge-disjoint triangles.

[Yuster, Theorem 2.1](https://math.haifa.ac.il/raphy/papers/triangrich.pdf#page=3) gives an earlier gain for sufficiently large graphs with a near-maximal cover cost. The [attribution review](review/README.md) compares the density hypotheses.
