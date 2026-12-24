# Which rounding survives taking disjoint copies?

24 December 2026. This note distinguishes a numerical sufficient condition from the cost of the actual cover. Use the [pair argument](../../frontiers/transport/proof.md) throughout. A maximum packing has $k$ members. Of the exceptional owners choose $r$ of type 3. There are $m$ others. Prescribe one edge of each chosen owner to meet every pair demand and request the opposite packed spoke at its unit. Let $b$ be the minimum number of additional edges needed for the surviving three-owner triangles.

## A universal threshold

For a fixed prescription, $b$ is additive under disjoint union with the prescribed data repeated. Indeed every demand is inside a component and different components have disjoint edge sets. The minimum of $m+b$ is also additive if choices in the two components are independent and the feasible set on their union is exactly the product. If the total number of chosen owners is specified but their allocation is allowed to vary, that last hypothesis must be checked separately.

Let $p=b$ or $p=m+b$. In any domain closed under copying, with $p$ and $r$ doubling on two identical copies, the universal assertions $p\le\lceil r/2\rceil$ and $p\le\lfloor r/2\rfloor$ are equivalent. Apply the first to the double and use integrality. In particular no instance with odd $r$ and $p=(r+1)/2$ can satisfy such a universal statement along with its double.

The comparison concerns the number of chosen owners. Two copies have $2r$ chosen owners and packing size $2k$. A failure of this sufficient condition alone would leave Tuza's inequality undecided.

## An additive bound using the existing purchases

For each unit $U$ write $N_U$ for the number of requests, with multiplicity, and let $o$ count units with odd $N_U$. The [unit purchase rule](../../frontiers/transport/proof.md#integral-assignment-and-savings) uses at most two edges per unit owner plus $\lfloor N_U/2\rfloor$ edges at $U$. The formula $\sum_U N_U=r$ gives

$$
\begin{aligned}
\tau(G)&\le 2(k-r-m)+3m+r+\sum_U\lfloor N_U/2\rfloor+b\\
&=2k+m+b-(r+o)/2.
\end{aligned}
$$

Thus $2(m+b)\le r+o$ suffices. Each side is additive on the fixed data. In particular each component of $G$ with an odd number of chosen owners contributes at least one odd unit. Distinct residual demand components inside one graph component can share units, as the [additional review](last-review.md) illustrates. Two identical odd components with $m+b=(r+1)/2$ each have enough budget in their union. This argument also counts several odd units in one connected component. It needs no connectivity assumption.

More precisely, put $w_U$ equal to the number of unit owners and let $c_U$ be the least size of a cover of the unit containing the requested edges. Fix minimizers $C_U$. Write $d=\sum_U c_U-|\bigcup_U C_U|$ for the repeated purchases saved. A valid total cost is

$$
2k+m+b-r+\sum_U(c_U-2w_U)-d.
$$

The owner edges, including any residual purchases needed for $b$, are outside the units. Counting a shared edge only once can only decrease the cost. This identifies a possible further saving when requests at different cliques are coupled.

## Two stress tests

Let $M=|E(G)|$. [Baron and Kahn, Theorem 1.3, p. 2](https://arxiv.org/pdf/1408.4870#page=2) give, for every fixed $\alpha>0$, arbitrarily large graphs of positive density depending on $\alpha$, with $\tau>(1-\delta)M/2$ and $k<(1+\alpha)M/4$, where $\delta$ tends to zero. Combining the inequalities gives

$$
m+b\ \ge\ (r+o)/2-(2k-\tau)
\ >\ (r+o)/2-2k(\alpha+\delta)/(1+\alpha).
$$

Choose $\alpha$ small and then take a sufficiently large graph to make the last loss less than any prescribed $\varepsilon k$. Every cover method that meets the $2k$ target on these graphs has less than $\varepsilon k$ of total excess over the true minimum. This rules out unavoidable linear waste on this family. It says nothing by itself about which types of owners actually occur there.

On $N$ disjoint four-cliques, $\nu=N$ and $\tau=2N$. Giving each face weight $1/2$ proves $\nu^{\ast}\ge2N$, and summing the six capacity constraints in each clique gives equality. Thus $2(\nu^{\ast}-\nu)=2N$, exactly equal to the actual saving $2\nu^{\ast}-\tau$. The [Ramsey estimate](../../../ramsey-cover/README.md) alone guarantees only $a(N)/4$ here, where $a(N)$ is the minimum independence number of a triangle-free simple graph on $N$ vertices. Even $a(N)\le N$ suffices to demonstrate the shortfall. The sharp Ramsey order makes the guaranteed term sublinear. This excludes a uniform conversion based only on that lower bound. It does not exclude a proof using additional structure to estimate the actual saving.
