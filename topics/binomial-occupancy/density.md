# Almost all bound lists for binomial occupancy

ProgramComputer with OpenAI Codex · 29 December 2026 UTC. Reviewed partial theorem for [issue 442](https://github.com/ProgramComputer/open-math-research/issues/442). [Sources and scope](scope.md) · [Independent agent-assisted review](review/review.md) · [Reproduction](README.md#reproduction). No Lean or Rocq proof.

## 1. Statement and main idea

Per Alexandersson's [all-orientations question](https://github.com/PerAlexandersson/RealRooted/issues/2641) asks about the polynomial

$$
P_d(t)=\sum_{0\le j_i\le d_i}\prod_{i=1}^n\binom{d_i}{j_i}\ t^{|\lbrace j_i:j_i>0\rbrace|}.
$$

The bounds $`d_i`$ count earlier neighbours of vertex $`i`$ in an ordered graph. For unrestricted orientations, the edges assigned to distinct later vertices are disjoint, so the binomial choices are independent. Any list can occur after prepending zero bounds. Take disjoint stars with all leaves before all centres. The question asks for real zeros for every list. Our sampling unit is a **list of bounds**. The result gives no proportion over graphs. The number of positive bounds is allowed to grow.

**Theorem 1.** Let $`D\ge2`$ and $`n\ge4`$. Among all ordered lists in $`\{0,\ldots,D\}^n`$, the fraction for which $`P_d`$ does not have $`n`$ simple negative zeros is at most

$$
C\frac{n^6\log^2(D+1)}{D}
$$

for an absolute constant $`C`$. In particular this fraction is $`O_n(D^{-1}\log^2 D)`$ at any fixed $`n`$, and is $`o(1)`$ whenever $`n^6\log^2(D+1)=o(D)`$.

These statements concern an asymptotic proportion. They cannot settle the universal conjecture. For example, repeated bounds are among the cases omitted by the proof.

Here is the idea. A coefficient with $`k`$ occupied positive values is close on a logarithmic scale to the score of a best partition of the sorted bounds into $`k`$ intervals, with an optional initial interval assigned value zero. The score uses the entropy approximation to the logarithmic binomial weights at the optimal common value for each interval. Cutting a pair of partitions in the right place shows that an insufficient gap in the coefficient inequality forces **two different** partitions of the same size to be almost optimal.

A near tie of this kind is rare. For a particular gap between adjacent bounds, one of the partitions splits there and the other joins the two bounds. Increase the larger bound and decrease the smaller bound, keeping their product fixed. Every partition with a split gains weight and no partition with a join gains weight. Thus near-optimal partitions disagree on that gap only for a short part of the curve. The proof needs no enumeration of partitions.

## 2. Binomial weights and interval scores

Sort $`0\lt d_1\lt \cdots\lt d_n\le D`$. For now suppose $`d_1\ge4`$ and all consecutive gaps are at least four. Work with natural logarithms. For real $`r\gt 0`$ and $`0\le y\le r`$ put

$$
f_r(y)=r\log r-y\log y-(r-y)\log(r-y),
$$

with $`0\log0=0`$. For a nonempty interval of consecutive indices $`I`$, define

$$
B(I)=\max_{0\le y\le\min_{i\in I} d_i}\sum_{i\in I} f_{d_i}(y).
$$

The unique optimizer $`z_I`$ satisfies

$$
\sum_{i\in I}\log((d_i-z_I)/z_I)=0,
\qquad
\tfrac12\min_{i\in I}d_i\le z_I\le \tfrac12\max_{i\in I}d_i.
$$

Indeed the derivative is strictly decreasing from positive infinity to negative infinity and each summand has its maximum at $`d_i/2`$. If the largest such maximum lies outside the common domain, its upper bound on $`z_I`$ already holds. The optimizer is strictly inside the common domain. Add an index 0 preceding the rows. Set $`B(I)=0`$ for an interval containing 0. Such a block means that all its rows receive value zero. A partition $`A`$ of $`\{0,\ldots,n\}`$ into $`k+1`$ consecutive nonempty blocks has score $`S_A=\sum_{I\in A}B(I)`$. Write $`M_k`$ for the maximum of these scores.

**Lemma 2.** For $`a_k=[t^k]P_d`$ and $`0\le k\le n`$,

$$
M_k-4n\log(D+1)\le\log a_k\le M_k+n\log(D+1).
$$

*Proof.* Sort any choice of labels $`j_i`$ without decreasing the weight. Indeed if $`u\lt v`$ are assigned in reverse to two rows of sizes $`r\lt s`$, feasibility gives $`v\le r`$ and $`\binom{r}{v}/\binom{r}{u}\le\binom{s}{v}/\binom{s}{u}`$ because $`\binom{r}{v}/\binom{r}{u}=\prod_{j=u+1}^v(r-j+1)/j`$. The sorted assignment therefore has interval blocks and the same number of distinct positive labels. The elementary binomial estimate

$$
e^{f_r(j)}/(r+1)\le\binom{r}{j}\le e^{f_r(j)}
$$

holds since $`j`$ is a mode of the binomial law with parameter $`j/r`$ and its probability lies between $`1/(r+1)`$ and 1. This also holds at the endpoints. The upper bound follows by counting at most $`(D+1)^n`$ assignments.

For the lower bound choose an optimal partition and take $`j_i=\lfloor z_I\rfloor`$ on each positive block. The optimizer bounds and the gap hypotheses make these values positive and strictly increasing from block to block. The gap between successive block optimizers is at least two. Rounding costs at most $`3\log(D+1)`$ per row. Indeed for $`y\in[\lfloor z_I\rfloor,z_I]`$ the derivative $`\log((d_i-y)/y)`$ has absolute value at most $`\log D+\max(0,-\log(d_i-y))`$ since $`y\ge1`$. The integral of the second term over the interval is at most one. The lower binomial estimate now proves the claim. $`\square`$

## 3. Why two distinct near-optimal partitions must exist

For integer endpoints $`0\le a\lt b\le n+1`$ write $`B(a,b)`$ for the score on $`\{a,\ldots,b-1\}`$. Partition cuts are vertices of a path from 0 to $`n+1`$, and each arc earns this score.

**Lemma 3.** If $`a\lt b\lt c\le d`$, then

$$
B(a,c)+B(b,d)\ge B(a,d)+B(b,c).
$$

*Proof.* For $`a=0`$ this follows by adding nonnegative summands on the right of the block starting at $`b`$. Otherwise let $`y`$ maximize the whole block $`[a,d)`$ and $`z`$ the middle $`[b,c)`$. When $`y\le z`$ use $`y`$ on $`[a,c)`$ and $`z`$ on $`[b,d)`$. The only change to the combined score is that rows in $`[c,d)`$ move toward their maxima at $`d_i/2\ge z`$. When $`y\gt z`$ use $`z`$ on $`[a,c)`$ and $`y`$ on $`[b,d)`$. The rows in $`[a,b)`$ move toward their maxima at $`d_i/2\le z`$. When $`y\gt z`$, the middle optimizer is feasible on the left since $`z\lt y\le d_a`$. When $`y\le z`$, extending to the right preserves feasibility of $`z`$. $`\square`$

**Lemma 4.** For $`1\le k\lt n`$, there are distinct partitions $`P,Q`$ with $`k+1`$ blocks apiece such that

$$
S_P+S_Q\ge M_{k-1}+M_{k+1}.
$$

*Proof.* Let $`A_0,\ldots,A_k`$ and $`B_0,\ldots,B_{k+2}`$ be the increasing endpoint lists of optimal paths for $`M_{k-1}`$ and $`M_{k+1}`$. The first endpoint of each list is 0, the last $`n+1`$. Choose the smallest $`j`$ with $`A_j\ge B_{j+1}`$. It exists and $`1\le j\le k`$. Then

$$
A_{j-1}<B_j<B_{j+1}\le A_j.
$$

Follow the first path through $`A_{j-1}`$, jump to $`B_{j+1}`$ and continue along the second path. Follow the second path through $`B_j`$, jump to $`A_j`$ and continue along the first. The new paths have $`(j-1)+1+(k+2-j-1)=k+1`$ and $`j+1+(k-j)=k+1`$ arcs respectively. At endpoint index $`j`$, one has $`B_{j+1}`$ and the other $`B_j`$, so they are distinct even when $`A_j=B_{j+1}`$. Lemma 3 gives the score comparison. $`\square`$

**Lemma 5.** Unless $`P_d`$ has $`n`$ simple negative zeros, there is a $`k`$ with $`1\le k\lt n`$ and there are distinct partitions $`P,Q`$ into $`k+1`$ blocks with

$$
\min(S_P,S_Q)\ge M_k-12n\log(D+1).
$$

*Proof.* Suppose $`a_k^2\gt 4a_{k-1}a_{k+1}`$ at each internal $`k`$. The ratios $`q_i=a_{i-1}/a_i`$ then satisfy $`q_{i+1}\gt 4q_i`$. Evaluate at $`t_k=-\sqrt{q_kq_{k+1}}`$. The two terms adjacent to $`a_k t_k^k`$ each have magnitude $`\sqrt{q_k/q_{k+1}}\lt 1/2`$ times its magnitude. In each outward direction the terms alternate and decrease in absolute value by the ratio inequalities. Thus the sign at $`t_k`$ is $`(-1)^k`$. These points increase in absolute value. The signs alternate from zero through all the test points to a point sufficiently far to the left, giving $`n`$ distinct negative roots.

If instead a coefficient inequality fails, Lemma 2 gives

$$
2M_k-M_{k-1}-M_{k+1}\le 10n\log(D+1)+\log4.
$$

Apply Lemma 4. Neither of the two new paths scores above $`M_k`$, so neither falls more than $`12n\log(D+1)`$ below it. $`\square`$

## 4. Measuring near ties

We work in a continuous cube to avoid any assumption on how a curve meets the integer lattice. Let the original unsorted bounds be sampled independently and uniformly from $`\{0,\ldots,D\}`$. The probability that some bound is below four or that two differ by less than four is $`O(n^2/(D+1))`$ by a union bound. Omit this event. Independently add a uniform variable on $`[0,1)`$ to each bound. Without conditioning, the resulting coordinates are independent uniform points in $`[0,L)`$ for $`L=D+1`$. On the event under consideration, the order is preserved.

This change increases each partition score by at most $`n(\log L+1)`$. To see this, increasing $`r`$ increases $`f_r(y)`$ for fixed feasible $`y`$, so it suffices to compare all rows $`r`$ with $`r+1`$. The common optimizer $`y`$ for a new positive block satisfies $`y\ge5/2`$. Using $`y-1`$ in the old block is feasible. The difference $`f_{r+1}(y)-f_r(y-1)`$ is bounded above by $`(r+1)\log(r+1)-r\log r\le \log L+1`$ since $`y\log y-(y-1)\log(y-1)\ge0`$. The same increase bound holds for the maximum over partitions. Thus the event in Lemma 5 produces two distinct partitions within

$$
E=16n\log L
$$

of the maximum for their common number of blocks, on real coordinates in $`[0,L)`$. We bound the probability of this larger event in the unconditional continuous cube. Write its sorted coordinates as $`r_1\lt \ldots\lt r_n`$.

**Lemma 6.** For fixed $`k`$, a cut after index 0 can differ between two such near-optimal partitions with probability at most $`2nE/(L\log 2)`$. For a cut between adjacent positive coordinates $`u\lt v`$, fix the remaining coordinates and $`s=\sqrt{uv}`$. As $`v`$ increases with $`u=s^2/v`$, the set of values where $`u,v`$ remain adjacent, $`v-u\ge H\gt 0`$ and this cut differs between two near-optimal partitions has length at most $`2EL/(H\log2)`$.

*Proof.* The derivative of a positive block score in a row parameter $`r`$ is

$$
\frac{\partial B}{\partial r}=-\log(1-z_I/r).
$$

Indeed the derivative at the interior optimizer with respect to $`y`$ vanishes and the optimizer varies smoothly by strict negativity of the second derivative. For a zero block the derivative is zero. If the first cut differs, one score uses $`r_1`$ in the zero block and another begins a positive block there. The latter gains at rate at least $`\log 2`$ when $`r_1`$ increases, by the optimizer lower bound. For fixed other coordinates and fixed identity of the minimum, the best score requiring the cut minus the best score forbidding it therefore increases at rate at least $`\log 2`$ in the sense of differences. Both scores can lie within $`E`$ of the maximum only when their difference lies in $`[-E,E]`$. Divide the resulting length bound by $`L`$ and take a union over the $`n`$ identities.

Now consider $`u,v`$. The range of $`v`$ for which the two coordinates remain adjacent and ordered is an interval. Indeed both move outward from $`s`$, one to the left and the other to the right. The additional gap condition gives a subinterval. If the cut splits them, $`u`$ ends a block with derivative at most $`\log 2`$ and $`v`$ starts a positive block with derivative at least $`\log 2`$. Since $`du/dv=-u/v`$, the score gains at rate at least

$$
(1-u/v)\log2\ge H(\log2)/L.
$$

If they are joined, the score is constant for a zero block. For a positive block with common optimizer $`z`$, it has nonpositive derivative along the curve because $`g(x)=-\log(1-x)`$ is convex and $`g(0)=0`$, so

$$
g(z/v)=g((u/v)(z/u))\le (u/v)g(z/u).
$$

Take two parameter values in the allowed interval and fix a maximizing split at the smaller value. The gain for this fixed split is a lower bound on the increase of the best split score, even if its maximizer changes. Every join score is nonincreasing, so their maximum is nonincreasing too. Near-optimality of both possibilities again puts their score difference in $`[-E,E]`$, proving the length bound. $`\square`$

**Proof of Theorem 1.** Count using both differing cuts. If the cut after 0 differs, sum the first bound of Lemma 6 over $`k`$. Otherwise two partitions with the same number of cuts must differ at **at least two** positive gaps. Let the largest differing gap be $`v-u`$ and choose the dyadic integer $`H\in\{1,2,4,8,\ldots\}`$ with $`H\le v-u\lt 2H`$. This is possible since the bounds omitted earlier leave every gap larger than one.

Fix $`k`$ and the two labelled coordinates giving $`u,v`$. In the variables $`(s,v)`$ the area element is $`(2s/v)\,ds\,dv\le2\,ds\,dv`$. By Lemma 6 the length in $`v`$ is $`O(EL/H)`$. The second differing gap is also below $`2H`$. Thus either

1. some two remaining coordinates differ by at most $`2H`$, an event of unconditional probability $`O(n^2H/L)`$ among the remaining coordinates, or
2. another coordinate is within $`4H`$ of $`s`$, since $`s`$ is between $`u`$ and $`v`$ and the second gap shares one of their endpoints. For fixed remaining coordinates the allowed $`s`$ then have total length $`O(nH)`$.

For fixed $`k`$, labelled pair and scale, the Jacobian bound and Lemma 6 give a factor of $`4E/(H\log 2)`$ after integration in $`v`$ and division by $`L`$. In the first case allow every $`s\in(0,L)`$ and bound the probability over the remaining coordinates by a union bound on pairs. In the second case bound the eligible length in $`s`$ by $`8(n-2)H`$ and divide by $`L`$. In total the probability is at most

$$
\frac{4E}{H\log2}
\left(4\binom{n-2}{2}\frac{H}{L}+8(n-2)\frac{H}{L}\right)
=\frac{8(n-2)(n+1)E}{L\log2}.
$$

This integral uses no independence after conditioning on a near tie. Summing over fewer than $`n`$ choices of $`k`$, at most $`n^2`$ ordered pairs and $`O(\log L)`$ scales gives $`O(n^6\log^2 L/L)`$.

The bounds for the omitted events are absorbed by this estimate. $`\square`$

## 5. Rays and a failed approach to the universal conjecture

**Proposition 7.** In the cone $`0\lt r_1\lt \ldots\lt r_n`$, remove the sets where two different partitions with the same number of blocks have equal scores. Each such set separately is a smooth analytic hypersurface when nonempty. For any remaining $`r`$, if $`d_i/N\to r_i`$ as $`N\to\infty`$ then $`P_d`$ eventually has $`n`$ simple negative zeros. The same conclusion holds at excluded directions whenever $`M_0,\ldots,M_n`$ is strictly concave at $`r`$.

*Proof.* The optimizer equation with a nonzero derivative in $`y`$ gives analytic dependence on each bound. For different partitions there is a split in one and a join in the other. The product-preserving variation of Lemma 6, or the first-coordinate variation in the case of the initial cut, gives a nonzero directional derivative of the score difference. Lemma 4 gives strict concavity when there are no ties. For fixed $`n`$, use $`D_N=\max_i d_i(N)=O(N)`$ in Lemma 2. The minimum and gaps all exceed four eventually. The entropy $`f_r(y)`$ is homogeneous of degree one in $`(r,y)`$, and a finite maximum of continuous scores is continuous. Thus $`N^{-1}\log a_k\to M_k(r)`$. Strict concavity therefore gives the coefficient inequalities in the proof of Lemma 5. $`\square`$

The argument also locates the roots. Write $`-x_j`$ for the $`j`$-th root in order of increasing absolute value. Under strict concavity of the scores at every interior index,

$$
\lim_{N\to\infty} x_j^{1/N}=\exp(M_{j-1}-M_j).
$$

Indeed $`P_d(t)=\prod_{j=1}^n(1+t/x_j)`$ since $`a_0=1`$. Thus $`a_k`$ lies between $`1/(x_1\cdots x_k)`$ and $`\binom nk/(x_1\cdots x_k)`$. Take logarithms, divide by $`N`$ and subtract consecutive limits.

One might try to prove interlacing after deleting any one row. For degrees $`n`$ and $`n-1`$, weak interlacing requires $`x_i\le y_i\le x_{i+1}`$ for $`1\le i\lt n`$, where the $`x_i`$ and $`y_i`$ are the two lists of root magnitudes in increasing order, with the longer list first. The next example rules out that stronger assertion even for arbitrarily high degree. It leaves open an induction that inserts only at one end of the sorted list.

**Proposition 8.** For each $`n\ge 5`$, start with $`r=(1,2,3,6)`$ and append $`n-4`$ entries, each ten times the last. Let $`s`$ be the same list with 3 deleted. At all sufficiently large integers $`N`$, the two polynomials with bounds $`Nr`$ and $`Ns`$ have simple negative zeros but do not interlace.

*Proof.* The following are the successive values of $`\exp M_k`$ at the two initial profiles, starting with $`k=0`$. Intervals enclose the indicated value.

| Bounds | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| $`1,2,3,6`$ | 1 | $`524288/729`$ | $`[2304,2368]`$ | $`100000/27`$ | $`4096`$ |
| $`1,2,6`$ | 1 | $`65536/729`$ | $`432`$ | $`512`$ | |

Here are exact checks for the small maximizations. For a singleton $`a`$ the exponentiated score is $`2^a`$. On a pair $`a,b`$ it is $`(a+b)^{a+b}/(a^a b^b)`$, obtained at $`ab/(a+b)`$. For any block $`I`$ and positive $`x_i`$ with $`\prod_{i\in I}x_i=1`$,

$$
e^{B(I)}\le\prod_{i\in I}(1+x_i)^{r_i}.
$$

This follows by maximizing $`f_{r_i}(y)+y\log x_i`$ separately for each row at $`y=r_i x_i/(1+x_i)`$ and using cancellation of the linear terms at a common $`y`$. On $`2,3,6`$ the optimum $`y=3/2`$ attains this bound at $`x=(3,1,1/3)`$. On $`1,2,3`$, use $`y=4/5`$ for a lower bound greater than 36 (raise to the fifth power) and $`x=(4,2/3,3/8)`$ for an upper bound below 37. For $`1,2,3,6`$ and $`1,2,6`$ the vectors $`(16,1,1/2,1/8)`$ and $`(8,1,1/8)`$ give upper bounds below the displayed one-block positive optima. Taking products over all choices of cut positions gives the table. The [exact script](check_scores.py) evaluates every choice.

Both rows have strictly decreasing successive ratios. The second ratio of the first list is at most $`2368\cdot729/524288`$, strictly less than $`432\cdot729/65536`$ for the second list. For the larger polynomial, interlacing would require its second-smallest root magnitude to be at most that of the smaller polynomial. The root limits force the reverse strict inequality.

For the padding step let the last bound be $`b`$ and the total of all current bounds at most $`2b`$, true initially and preserved by adjoining $`10b`$. Any positive block joining this new bound to an old row has optimizer $`y\le b`$. Even allowing every old row its full maximum, the exponentiated score of such a partition is at most

$$
2^{2b}e^{f_{10b}(b)}=\left(4(10/9)^{10}9\right)^b<2^{10b}.
$$

For any positive block count, the value $`2^{10b}`$ is attainable or exceeded by making the new row a singleton and partitioning the older rows. Each new optimum with $`k\ge1`$ has exponentiated score $`2^{10b}`$ times the previous optimum for $`k-1`$. Thus the new ratio list prepends $`2^{10b}`$, strictly larger than every previous ratio since each was bounded by $`2^{2b}`$. The violating position shifts one place on both lists. Proposition 7 and the root limits prove the result. $`\square`$

A smaller exact instance uses the list $`3,8,11,17`$ and deletion of 11. Direct summation gives coefficient vectors in ascending order

$$
(1,466899503,25794885063,210424689625,313069339696),\qquad
(1,1264122,62466881,204704452).
$$

With $`u=-218/10000`$, the signs alternate at $`-1,-1/4,-1/10,u,0`$ for the quartic, and at $`-1,u,-1/1000,0`$ for the cubic. Thus the quartic has one root to the right of $`u`$, and the cubic has two. This is incompatible with interlacing.

**Last-vertex deletion on forests.** Build the disjoint stars described in Section 1. Place the centre being deleted last, after every other centre. The centres are pairwise nonadjacent, so this reordering leaves the polynomial unchanged. Deleting the last centre leaves its neighbours isolated, which has the same effect on the polynomial as deleting the corresponding row. Every orientation of a forest is acyclic. Thus both examples also obstruct last-vertex interlacing on ordered forests. The [original issue](https://github.com/PerAlexandersson/RealRooted/issues/2641) reports finite evidence for that property in the acyclic setting through six vertices. Neither example contradicts those finite checks.

## Reproduction

The density argument needs no computation. For the deletion checks use Python 3.10 or later with assertions enabled. Run the following from this directory.

~~~sh
python3 -B check_scores.py
~~~

The script prints the exponentiated score intervals and both finite coefficient vectors, then prints PASS. Only the Python standard library is required.
