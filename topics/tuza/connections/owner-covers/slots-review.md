# Independent review of ordinary repetitions at packed faces

25 December 2026. Independent agent-assisted mathematical review for Tuza #343. No Lean or Rocq verification.

**Verdict.** The [repetition theorem](slots.md) passes. The [common duplicate estimate](all-label.md) also passes. I found an incorrect maximizing index in the draft and checked the corrected maximum below. The correction preserves the claimed inequalities.

I used the [packing definitions](README.md#setup), the [redirection rule](redirect.md), the [comparison argument](blocks.md) and the [single-label analysis](isolated.md). The proof uses the established unit, unique-tip and first pair exchange results. I checked their application here. I did not independently reprove all the preceding packing exchanges.

## Scope

Fix a maximum packing of size $k$ and choose exceptional owners of type 3. Let $m$ count all other exceptional owners. Each chosen owner with pair demands uses one position in all of them. Retain two marked positions per chosen owner, including that preferred position when present. No other retained position may use a preferred position's packed spoke. Ordinary positions may repeat on either other edge of the same face, or in units with no preferred position. The conclusion is $\tau(G)\le 2k+m$. It gives Tuza's inequality when $m=0$. The argument leaves open the unrestricted conjecture, including whether this extension can accommodate nonuniform owners or repetitions at preferred spokes. The duplicate estimate alone allows nonuniform neighbors under its separate hypotheses.

## Cover and probability checks

1. **Count distinct edges.** Combine requests on each packed edge before using the priority rule. The [unit cover](checkpoint.md#the-cut-cover) charges one extra payment per packed face with requests on at least two distinct edges. A selected preferred request buys its spoke and opposite label. There can be one further requested edge in that unit. If all three edges are requested, buy the face. Different selected units at a label repeat the purchase of that label. These duplicate savings are separate from savings on omitted exceptional edges. Buying all edges of unchosen exceptional owners covers every triangle meeting those edges. The equal-bit purchases cover all three-owner demands. Every split chosen owner retains a purchased position with its opposite spoke. The two positions of a pair demand have the same label and meet in a vertex. A matching of eligible positions at that label therefore never omits both.
2. **Independence in one face.** A requesting owner has one vertex in the unit. Two outside pairs at that face cannot share a vertex. If the inside vertices coincided as well, two owners would share an edge. For distinct inside vertices and distinct tips, the common outside vertex and the two tips would form a residual triangle through the packed tip-to-tip edge outside its unique unit. Equal tips would violate the first pair exchange. This works even for multiple owners requesting the same packed spoke. Conditional on the face bits, each ordinary request prescribes the two outside bits and each preferred request prescribes one. The respective probabilities $1/4$ and $1/2$ do not depend on the face bits.
3. **Conditioning at one label.** Write the units as $U_i=\lbrace p,q,x_i,t_i\rbrace$ with common label $pq$. The distinct preferred spokes force distinct units. For an owner requesting at $U_i$, each of its outside vertices lies outside every $U_j$. Otherwise an owner edge to it would either belong to the residual graph or have two residual common neighbors $p,q$. Hence no competitor at $U_i$ uses $x_j$ for $j\ne i$. Write the preferred and second retained positions as $a_i b_i$ and $b_i x_i$. Prescribing the preferred request set $S$ determines each bit at $x_i$ from the bit at $b_i$ by complementing exactly for $i\in S$. Each assignment of the remaining bits has one completion, even if some $b_i$ coincide. This proves both uniformity of $S$ and the unchanged local law given the request at $i$. In particular a competitor comparison involving $x_i$ remains fair because the other endpoint cannot be $b_i$.
4. **Dependence across units.** For the common estimate, thinning gives conditional selection probability $1-J_i/2$ for each requesting candidate. This is at most the actual probability in every priority case. Independent tie choices and thinning coins give a product for the probability of no counted selections *given all bits*. For the mixed units the three nonspecial cases instead give the mean of two comparison indicators, a single comparison, or an independent fair coin for nonselection. At a special unit, fixing one ordinary requester on each other edge gives four sufficient comparison equations. After expanding the averages, set all exterior bits to zero and all unit bits except the $x_i$ to one, then recover the $x_i$. All requested indices have $x_i$ equal to one. Each required comparison holds, and fresh coins can be fixed as required. The resulting consistent affine system has rank at most $s+4t$ for $s$ nonspecial and $t$ special requesting indices. Its probability is at least $2^{-s-4t}$. This step requires no independence of requests across units.
5. **Averaging.** For a singleton special request set $\lbrace i\rbrace$ the exact nonselection probability is $p_gp_l$ by the unchanged local law. Each such set has probability $2^{-n}$. The other terms in the bound average by the independent preferred requests to $(3/4)^{n-m_0}(17/32)^{m_0}$. For the common estimate the expected number counted is $h/4$ and the probability of none is at least $(3/4)^h$. In both cases, deleting counted selections only decreases $\max(T-1,0)$. The identity $\max(T-1,0)=T-1+\mathbf 1_{T=0}$ gives the claimed savings. Linearity of expectation suffices to combine these savings with matching omissions.

## Matching bounds and correction

I directly counted all assignments of endpoint bits and one private bit per edge, counting an edge $ab$ as eligible when $\chi(a)\ne\chi(b)=\chi(x)$. For a triangle with zero, one or two pendant edges the probabilities of at least one eligible edge are $9/16,43/64,193/256$. For a four-clique minus one edge and a four-clique they are $95/128,101/128$. The star gives $1-(3/4)^h$ by the independent crossings on a tree.

For six edges, a spanning forest of size at least four gives a five-edge forest or a five-edge graph with one cycle. The cycle correction is largest at length three, so the single-omission bound is $193/256$. Forest rank at most three forces a four-clique, since components of ranks $d$ have at most $d(d+1)/2$ edges each. For $h\ge6$ **with no common vertex**, there are at least two different disjoint pairs. Each pair is simultaneously eligible with probability $1/16$. Their joint event requires at least three eligible edges, with probability at most $1/64$ by the forest or triangle test. This adds $7/64$, for a bound of $221/256$. A star is handled separately. From size seven onward its bound is at least $14197/16384>221/256$.

The draft of the common estimate placed the maximum of $1-h/72-(3/4)^h$ at $h=9$. Its forward difference $(3/4)^h/4-1/72$ is positive at 10 and negative at 11, and decreases strictly. The maximum is therefore at **11** and equals $30387245/37748736<221/256$. The smaller label sizes also satisfy their stated bounds.

## Independent cost calculation

I recomputed face probabilities from counts of individual requests. For $g$ ordinary positions on a spoke I used weight $\binom{g}{j}3^{g-j}/4^g$ for exactly $j$ requests, with a fair binary choice for each preferred spoke. I summed the weights of outcomes with two or three occupied edges for the charge, and of outcomes with a preferred request and at most two occupied edges for selection in a special unit.

* The 146 sorted triples of positive total at most 14 have maximum ordinary charge per position $80771/1179648$ at $(3,3,3)$. At total 15 or more the allocation already exceeds one.
* For zero through seven ordinary positions on one other spoke, the least allocation surplus is $11/128$ with one preferred and $1/384$ with two preferred. Both occur at three ordinary positions.
* For a special unit, replacing its nominal charge $1/6+(g+l)q$ by its actual expected charge $C$ and its nominal selection $1/4$ by $G$ changes the budget by $G-C+(g+l)q-1/12$. Over the 90 unordered positive pairs of total at most 19 the minimum is $64855/1179648$ at $(4,4)$. At total at least 20 the lower bound is $11/36$, above every needed adjusted minimum.

For each of the 21 choices $1\le m_0\le n\le6$ I summed the request-subset weights by the two counts $s,t$ and applied the singleton correction. The adjusted margins add over special units, so minimizing each separately bounds all combinations. In every row the smallest total slack occurs at $m_0=1$.

| Label size | Minimizing pair | Least total slack |
| --- | --- | --- |
| 1 | $(3,3)$ | $11/576$ |
| 2 | $(3,3)$ | $2911/147456$ |
| 3 | $(4,4)$ | $40453/4718592$ |
| 4 | $(4,4)$ | $410977/9437184$ |
| 5 | $(4,4)$ | $426931/6291456$ |
| 6 | $(4,4)$ | $3500297/37748736$ |

At $n\ge7$ with a special unit the slack is at least $221/256-1+7/72+1/20=121/11520$. With none, the corrected common bound suffices. I also ran the supplied [checker](slots.py) with `python3 -B slots.py` and compared the output with [the recorded log](slots.log). They matched exactly.
