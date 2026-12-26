# Choosing links before applying a triangle-free independence bound

26 December 2026 UTC. Extension of [the sealed-square packing bound](obstruction.md). No formal proof or priority claim. [Independent review](extensions-review.md).

## 1. The criterion

Use the notation of [Theorem 1](obstruction.md). In the multigraph of exceptional components choose any maximal matching of size $h$. Recall that a link of $D[U]$ is available when its square contains a resource belonging to an unmatched exceptional component.

**Theorem 8.** If some choice of at most one available link per unmatched exceptional component hits every triangle of $D[U]$, then

$$
p\le 2b/3.
$$

In particular, this holds whenever $D[U]$ is triangle-free. It allows squares shared between exceptional components and arbitrary cycles in the graph $F$ of [Theorem 5](arrays.md). Under the additional hypotheses that every square side and every exterior triangle edge belongs to $P$, the same independent-bit argument as [Corollary 7](arrays.md#5-the-cover-consequence) yields $\tau(G)<2b$ if $b>0$.

The idea is to absorb one additional conflict per unmatched exceptional component. Deleting links in the auxiliary graph is only for computing an independent set. At the packing stage we compensate every conflict thereby created.

## 2. Counting deletions

An exceptional component has six squares. In at most two of these can the complementary resource have a vacant side. Indeed, suppose two squares with a vacant complementary side shared a row, meaning an owner on their exceptional resources. Remove the row from $P$. In each square the freed side and a vacant complementary side give an available face. Adding both beats $P$. Thus such squares correspond to disjoint edges of the four-clique.

Extend the chosen links by one link from each unmatched exceptional component that offers one but is not yet represented. Write $m$ for the number now chosen. An unmatched component offering no link must have at least four squares with a second exceptional resource. Each of these meets a matched component, by maximality. At most $z-h$ squares can join unmatched components to matched ones. Therefore

$$
m\ge c-2h-\frac{z-h}{4}.
$$

The observation on vacant sides was also made in [the independent array review](arrays-review.md).

## 3. Using the independent set

Delete the $m$ chosen links from $D[U]$ to obtain a triangle-free subcubic graph $J$. Its number $e$ of edges satisfies

$$
e\le 2p-6c-m.
$$

In fact the $2p$ resources include $6c$ exceptional ones, and each remaining resource gives at most one link.

The [Heckman–Thomas theorem](https://thomas.math.gatech.edu/PAP/514.pdf#page=1), [Discrete Mathematics 233 (2001), 233–237](https://doi.org/10.1016/S0012-365X(00)00242-9), gives $7\alpha(J)\ge4u-e-\lambda$, with $\lambda$ counting difficult components. Each difficult component contains a pentagon or a four-clique with two opposite edges subdivided twice each. Hence $5\lambda\le e$, giving

$$
35\alpha(J)\ge20u-6e.
$$

Keep a maximum independent set of $J$, and perform the packing of [Lemma 2](obstruction.md#2-matching-exceptional-components). Every link of $D[U]$ with both endpoints retained was deleted in forming $J$. For each such link, keep both owners of the exceptional resource on its square instead of just one in the associated component. These changes occur in distinct unmatched components. Each costs one square face and adds one owner. Thus $x=b-p-c$ satisfies $x\ge h+\alpha(J)$.

Set $g=3(x-h)-u$. Multiplying the independence estimate by three gives

$$
35g\ge25u-18(2p-6c-m).
$$

We have $p=6c-z+w$ and $2u=9c+g+3h-3z+3w$. Substitution and the bound on $m$ yield

$$
\begin{aligned}
45g&\ge9c+75h-3z+3w+36m,\\
45(g+3h-c)&\ge147h-12z+3w\ge15h+3w.
\end{aligned}
$$

The final inequality uses $z\le11h$. Since $g+3h-c=2b-3p$, this proves the claim. $\square$
