# Building the links, matchings and blocks

Proof of [Lemma 2 for maximum packing support](exact-support.md#3-specification-of-the-example). 26 December 2026 UTC. Proposed argument. No Lean or Rocq verification.

We use the parameters of that lemma. In particular $\epsilon=C^{-3}$, $k=s^2$, $n=h^5$, $t=h^4$, $\lambda=s/h^2$, $a=n\lambda$, $m=t\lambda$ and $q=ta=nm$. The order of choices is important. Keep $C$ large and fixed, take $s$ sufficiently large depending on $C$, then let $h$ tend to infinity. The constants multiplying errors of order $\epsilon q$ or $\epsilon ka$ below are absolute. Bounds with constants depending on $s$ will only be used in errors tending to zero relative to those scales.

## 1. The three random choices

1. Join each vertex of $V$ to each vertex of $X$ independently with probability $\lambda$. Write $N_x\subset V$ for the neighborhood of $x$ and $M_v\subset X$ for the neighborhood of $v$.
2. At each $x$, pair $N_x$ uniformly at random, leaving one vertex unmatched if its size is odd. Each pair gives a matching edge. Make the choices independently for different $x$.
3. On $V$ let $D$ join pairs $u,v$ with $M_u\cap M_v=\varnothing$. To form one block take two independent uniform ordered edges of $D$ conditioned on having disjoint endpoints. Use them as its red edges, and join all other pairs of the four endpoints in blue. For each of the four blue edges choose one further vertex, using a uniform ordered sample of four distinct vertices outside the block. Join the chosen vertex to both endpoints of the corresponding blue edge. These are the auxiliary edges. Repeat independently $P$ times, conditional on the links.

The red pairs have no common clique neighbor by construction. Though their density will be very small when $s$ is large, it tends to a positive number with $s$ fixed. This lets us choose the blocks **after** the links, retaining all independence in the first step.

We use estimates that hold with probability tending to one. First fix links satisfying Section 3. The other steps are independent conditional on those links.

## 2. Elementary tail bounds

Here are the estimates used in the proof. If independent random variables take values in $[0,b]$, with total mean $\mu$, then for $0<u\le 2M$ where $M\ge\mu$,

$$
\Pr\bigg(\bigg|\sum_i Z_i-\mu\bigg|\ge u\bigg)
\le 2\exp(-u^2/(4bM)).
\tag{6}
$$

Indeed the centered variables have absolute value at most $b$ and the sum of their second moments is at most $bM$. Apply $e^y\le1+y+y^2$ for $|y|\le1$ at parameters $\pm u/(2bM)$ and use Markov's inequality.

We also use the same argument for successive increments of conditional expectations when exposing random choices. If there are at most $N$ increments each bounded in absolute value by $b$, their conditional second moments sum to at most $Nb^2$. Successive conditioning gives a tail bound $2\exp(-u^2/(4Nb^2))$ for $0<u\le2Nb$. For independent objects, changing one object by itself bounds the corresponding increment. For a uniform pairing expose a uniform random permutation and pair successive entries, leaving the last unused if necessary. Two possible choices of the next entry can be coupled by a transposition in the unfinished part of the permutation. This changes at most two pairs, so the number of pairs in any fixed family changes by at most two. Thus counts in all the matchings combined admit this bound with $b=2$ and $N=\sum_x|N_x|$.

All uniform $o(1)$ assertions below using these bounds may be obtained with relative or normalized errors $1/\log h$ unless a different choice is indicated.

## 3. Properties of the links

**Sizes and edge counts.** With probability tending to one, uniformly in the indicated vertices,

$$
|M_v|=(1+o(1))m,\quad |N_x|=(1+o(1))a,\quad
|N_x\cap N_y|=(1+o(1))a\lambda\quad(x\ne y).
\tag{7}
$$

Apply (6) to the binomial counts, whose means grow at least as fast as $a\lambda=s^2 h$. Also $\max_{u\ne v}|M_u\cap M_v|\le\lceil\log h\rceil$ with probability tending to one. Indeed for $r=\lceil\log h\rceil$ the probability for one pair of reaching $r$ is at most $\binom tr\lambda^{2r}\le(ek/r)^r$.

The link estimate in Lemma 2(1) follows from (6) with $M=q$ and a union bound over $2^{n+t}$ choices of sets. In particular, uniformly over $S\subseteq V$,

$$
\sum_{y\in X}\big||S\cap N_y|-\lambda |S|\big|=o(q).
\tag{8}
$$

Use the link estimate separately on the sets of positive and negative deviations. A local version also holds. For every $x$ and $S\subseteq N_x$,

$$
\sum_{y\ne x}\big||S\cap N_y|-\lambda |S|\big|=o(t a\lambda).
\tag{9}
$$

Condition on $N_x$ with $|N_x|\le 2a$. The other links are independent. Apply (6) with $M=2ta\lambda$ over all $S\subseteq N_x$ and $Y\subseteq X\setminus\lbrace x\rbrace$ to the number of links between $S,Y$. Here $ta\lambda$ has order $h^5$ while $2a+t=O_s(h^4)$. Splitting positive and negative deviations and taking the union over $x$ gives (9).

**The graph of disjoint pairs.** Write $\delta=e^{-k}$, fixed during the limit in $h$. Uniformly over vertices and distinct pairs in $D$, the degrees are $(\delta+o(1))n$ and the numbers of common neighbors are $(\delta^2+o(1))n$. To see this, condition on one or two sets $M_v$ satisfying the size and intersection estimates above. A further vertex avoids their union with probability $(1-\lambda)^{(1+o(1))m}$ or $(1-\lambda)^{(2+o(1))m}$ respectively. Since $\lambda m=k$ these tend to $\delta,\delta^2$. Apply (6) to the remaining independent trials and sum the failure bounds over the vertices and pairs.

Consequently the endpoint of a uniform ordered edge of $D$ is uniform up to a factor $1+o(1)$, even pointwise. Also, for each fixed partition of $V$ into two parts of proportions $\rho_1,\rho_2$, the ordered pair of part indices has probabilities $\rho_i\rho_j+o(1)$ uniformly over all such partitions. Indeed, for any $S\subseteq V$,

$$
\sum_{v\in V}\big(|N_D(v)\cap S|-\delta|S|\big)^2=o(n^3).
$$

Expand the square using the degree and common-neighbor estimates, with $O(n^2)$ allowed for diagonal terms. Cauchy–Schwarz gives the desired estimate on edge counts between any two subsets. Conditioning two independent ordered edges to be disjoint changes probabilities of events by $O_s(1/n)$ since each endpoint is nearly uniform.

**Common-neighbor test on almost all pairs.** For $Y\subseteq X$ of size at least $(1/2-\epsilon)t$, call a pair $u,v$ bad for $Y$ if

$$
|Y\cap M_u\cap M_v|<(1/2-2\epsilon)k.
$$

Uniformly over $Y$, the fraction of bad unordered pairs is at most $\epsilon^4$. For fixed $Y$ the expected fraction is at most $2\exp(-\epsilon^2 k/4)$ by (6), so choose $s$ large enough to make this below $\epsilon^4/2$. Exposing the independent sets $M_v$ one at a time gives increments bounded by $2/n$ for this fraction. Section 2 gives a failure bound $\exp(-\Omega_\epsilon(n))$ up to a constant factor, sufficient for all $2^t$ sets $Y$.

For later use there is also an absolute constant $A$ such that

$$
\sum_{\lbrace u,v\rbrace\subset V}|M_u\cap M_v|^2\le A k^2 n^2 .
\tag{10}
$$

Indeed this sum is $\sum_{x,y\in X}\binom{|N_x\cap N_y|}{2}$. By (7) it is at most $2ta^2+2t^2(a\lambda)^2$ for all large $h$. Use $t\lambda^2=k\ge1$.

Fix links satisfying all these properties.

## 4. Uniform matching edge counts

Let $J(S)$ count matching edges inside $S\subseteq V$ before deletions. We prove the following two estimates.

$$
\begin{aligned}
J(S)&=\frac{m}{2n}|S|^2+o(q) &&(S\subseteq V),\\
J(S)&=\frac{m}{2n}|S|^2+O(\epsilon ka) &&(S\subseteq N_x,\ x\in X).
\end{aligned}
\tag{11}
$$

For the global estimate put $s_y=|S\cap N_y|$. Pairing an odd set is equivalent to adding one dummy element and pairing the resulting even set. The expectation from $y$ is $\binom{s_y}2/(b_y-1)$ where $b_y=|N_y|$ rounded up to even. Since $b_y=(1+o(1))a$, the expectation of $J(S)$ is

$$
(1+o(1))\sum_y s_y^2/(2a)+O(t).
$$

Using $s_y\le 2a$ and (8) we can replace $s_y$ by $\lambda |S|$ in this sum at cost $o(q)$. The result is $m|S|^2/(2n)+o(q)$. The permutation estimate in Section 2 gives the desired concentration simultaneously for the $2^n$ choices since $q/n=m$.

For the local estimate fix $x$ and $S\subseteq N_x$. Ignore the pairing at $x$ itself, which contributes at most $a$. This is at most $\epsilon ka$ for our choice of sufficiently large $k$. For $y\ne x$ we have $s_y\le 2a\lambda$ by (7). Applying (9) instead of (8), we obtain uniformly

$$
\sum_{y\ne x}\frac{s_y^2}{2a}=\frac{m}{2n}|S|^2+o(ka).
\tag{12}
$$

Here the replacement error is bounded by $O(\lambda)$ times the left side of (9), and $ta\lambda^2=ka$. The single absent main term is negligible. The terms from rounding or from replacing $s_y(s_y-1)$ by $s_y^2$ have aggregate size $o(ka)$ as well, since $\sum_{y\ne x}s_y/a=O(t\lambda)$ and $t\lambda=m=o(a)$.

The number of relevant pairs is now too small for the preceding permutation estimate. We use the fact that each $y\ne x$ contributes very little in expectation.

**Lemma 3 (sparse pairings).** In a uniform pairing of an even number $b$ of elements, let $Z$ be the number of pairs inside a specified subset of size $l\le b/4$. Write $\mu=\binom l2/(b-1)$. For $b\ge 6$, the variable $Z$ dominates a Bernoulli variable of mean at least $\mu-2\mu^2$. It is dominated by a sum of independent Bernoulli variables of total mean at most $\binom l2/(b-2l)$.

**Proof.** For the lower estimate take the indicator of the event $Z\ge1$. Its expectation is at least $\mathbb E Z-\mathbb E\binom Z2$. Two distinct specified pairs can both occur only if disjoint, in which case the probability is $1/((b-1)(b-3))$. This gives the lower bound.

For the upper estimate repeatedly take one remaining subset element and reveal its partner. At step $j$, starting with $j=0$, there are at most $l-j-1$ possible partners inside the subset and at least $b-2l$ possible partners altogether. Decide success with a fresh independent uniform variable on $[0,1]$ and then choose uniformly from the indicated class. Comparing to the threshold $(l-j-1)/(b-2l)$ for each of $l$ steps, even after the process stops, gives the stated upper bound. $\square$

Apply this to $l=s_y$, $b=b_y$, separately for all $y\ne x$. Here $l/b=O(\lambda)$ and $\mu=O(a\lambda^2)=O_s(1/h)$ uniformly. Thus both bounding sums can be taken with total means differing from (12) by $o(ka)$ since $\sum_y \mu^2\le(\max_y\mu)\sum_y\mu$ for the included terms. The choices for distinct $y$ are independent. The means are at most $4ka$ for large $h$. By (6), errors greater than $\epsilon ka$ from those means have probability at most $2\exp(-\epsilon^2ka/16)$ on each side. Take a union bound over at most $t\thinspace 2^{2a}$ choices of $x,S$. This works for $k$ sufficiently large in terms of $\epsilon$. Including the contribution at $x$ proves (11).

For any $Y$ as in Lemma 2(3), the expected number of matching edges bad for $Y$ is at most

$$
\frac2a\sum_{\lbrace u,v\rbrace\text{ bad for }Y}|M_u\cap M_v|=O(\epsilon^2 q).
$$

Indeed use Cauchy–Schwarz, (10), the fraction $\epsilon^4$ of bad pairs and $kn^2/a=q$. The permutation estimate with deviation $\epsilon q$ and a union bound over $2^t$ choices give at most $O(\epsilon q)$ such matching edges simultaneously.

## 5. The blocks and auxiliary edges

For each family of four blue block edges and eight auxiliary edges in one draw, any fixed edge among the twelve has endpoints in $S\subseteq V$ with probability

$$
(1+o(1))(|S|/n)^2+O_s(1/n).
\tag{13}
$$

For a blue block edge its endpoints come from independent ordered red pairs, so this follows from Section 3 before conditioning the pairs to be disjoint. That conditioning changes probabilities by $O_s(1/n)$. For an auxiliary edge the outer vertex is uniform outside the four block vertices, and the same estimate follows. In either case any family of at most $\epsilon^4 n^2$ unordered pairs contains the edge with probability at most $O(\epsilon^4)+o(1)$ with an absolute constant on the first term.

The contributions from different draws are independent with values in $[0,12]$. For $S\subseteq N_x$, (13) gives expected contribution over all draws

$$
12P(|S|/n)^2+o(ka).
$$

The additive error $O_s(P/n)=O_s(m)$ is $o(ka)$ and $P(a/n)^2\le ka/C$. For the local estimates the total mean is at most $60ka$ for large $h$. Apply (6) with $b=12$, $M=60ka$, $u=\epsilon ka$. The exponent is at least $\epsilon^2ka/2880$. It suffices for the union bound over $t\thinspace 2^{2a}$ choices by selecting $k$ large enough in terms of $\epsilon$. Combining with (11) proves (1), since $12P/n^2=12m/(Cn)+O(1/n^2)$.

For all $Y$ the expected number of bad occurrences among the twelve edges per draw is at most $O(\epsilon^4 q)+o(q)$. Apply (6) with deviation $\epsilon q$, $M=12q$ and take the union bound over $2^t$ sets. With the matching estimate this proves Lemma 2(3).

For the partition cost, the four endpoints of the two red pairs have part indices distributed up to $o(1)$ as four independent draws with probabilities $\rho_1,\rho_2$. This is the uniform two-part estimate of Section 3 and independence before conditioning on disjointness. By [the block cost calculation](reservoir.md#2-size-choices-and-the-block-family) the expected cost in a draw is at least $11/4-o(1)$. Each auxiliary edge has probability at least $1/2-o(1)$ of having both ends in the same part by (13). The total expectation over $P$ draws is at least $11P/4+4P-o(q)$. The same bounded independent sum estimate with $u=q/\log h$ works simultaneously over all $2^n$ partitions. Apply the global part of (11) to both parts. This proves Lemma 2(4).

## 6. Removing accidental coincidences

We verify that the repetitions and additional triangles cost $o(q)$ edge occurrences. Work conditional on the fixed links, before fixing either the pairings or the blocks. The independent groups of base-vertex edges are the matching at each $x$ and the fourteen edges, including both red edges, in each block with its auxiliary triangles. For any fixed unordered pair of base vertices the expected number of groups containing it is at most

$$
w=O_s\left(\frac{\log h}{a}+\frac{P}{n^2}\right)=O_s(\log h/h^3).
$$

The matching bound uses the maximum number $\lceil\log h\rceil$ of common clique neighbors and the size estimates (7). For a block group the red edge distribution gives probability $O_s(1/n^2)$ for any given pair, since $D$ has positive limiting density for fixed $s$. The blue block and auxiliary edges have the same pointwise upper bound by their construction.

By independence of distinct groups the expected number of pairs of repeated occurrences is $O(n^2w^2)$. The expected number of triangles whose edges come from three different groups is $O(n^3w^3)$. If two edges of a triangle come from one group, that group must be a block group since a matching contains no adjacent edges. Each block group gives only a bounded number of choices of two incident edges. The expected number with a closing edge from another group is therefore $O(Pw)$. All three bounds are $o(q)$ since $q=sh^7$. These estimates count choices of occurrences, not just distinct underlying triangles.

By Markov's inequality the total number of these defects is $o(q)$ with probability tending to one. Hence this requirement and the estimates of Sections 4 and 5 hold simultaneously. Fix an outcome with all properties.

For each defect remove every participating block group and, for any participating matching edge, its pairing triangle including both links. Also remove the at most $t$ unpaired links. A single defect costs a bounded number of edges, so these deletions cost $o(q)$. Afterward all occurrences are distinct. Any remaining triangle in $V$ lies in one block group. Within such a group each of the four distinct auxiliary vertices sees just the two endpoints of its own blue edge, giving exactly the prescribed triangles. No deletion creates a new triangle. This proves Lemma 2(5) and finishes the construction. $\square$
