# Review of local exchanges and triangle cover moments

**Verdict on 24 December 2026.** This independent, nonblind, agent-assisted mathematical review passes the [bounded exchange obstruction](../README.md), the [odd-order companion](../odd.md) and the [specified moment gap](../moments.md). I found no substantive mathematical gap. These are obstructions to proof methods for [Tuza’s conjecture](https://doi.org/10.1007/BF01787705). Both graph families satisfy the conjecture. Lean or Rocq coverage is ⬜ None. I recommend two literature comparisons below. This review makes no novelty claim.

## Construction and all possible triangles

The definitions agree with the edge-disjoint packing and edge-cover conventions in [Krivelevich, pp. 281–282](https://www.math.tau.ac.il/~krivelev/2.pdf#page=1). The alteration argument works because the negative exponent in the independent-set union bound has order $n^{21/20}$ and the expected number of triangles is sublinear. Taking a component of small independence ratio is legitimate since the whole ratio is a weighted average. The Cartesian product with $K_2$ preserves triangle-freeness and does not increase the ratio. The layer switch supplies a perfect matching and maps every independent set to a disjoint one.

The hypotheses of [Hoory, Theorem 1.1, version 3, p. 2](https://arxiv.org/pdf/2401.01238v3#page=2) hold for $K_{3,q}$. Two steps in the universal covering tree beyond the initial vertex have branching product $2(q-1)$. Each component of the lift still has the same positive fiber size over every base vertex, since each base edge induces a bijection on fibers within that component. The component size diverges with the girth since the minimum degree is at least two. For any fixed $q,t$, Hoory's bound permits any positive $c<1/\log(2(q-1))$ for natural logarithms after discarding finitely many radii. In the elementary switching proof the distant pair exists by counting bad endpoints in a matching. A cycle using both replacement edges either crosses between the two distant regions again along old edges or has length at least $2+2(\ell-1)$. Thus the switch strictly reduces the count of shortest cycles at the current girth.

No two clones of one point are adjacent. Opposite ends of an old edge determine a unique block by exclusion of four-cycles. Its three indices then determine the old triangle. A new edge determines a unique length-four path between its projected ends by exclusion of cycles of length at most eight. This uniqueness holds among *all* length-four simple paths, whatever the labels. With two types, the old edges of a triangle give such a path because the two same-type endpoints cannot belong to one block. With three types, two equal blocks force the third equal by uniqueness of a common block. Three distinct blocks would make a six-cycle. With just one type, a repeated root gives a triangle of labels by uniqueness of the third path. Distinct roots preclude backtracking even at the junctions because the type of every root is the same and each block has only one point of that type. Girth greater than twelve excludes the resulting walk. This checks the full triangle list.

For a fixed clone there are $qt$ incoming and $qt$ outgoing old neighbors. Each possible incoming label $b$ specifies one root point and gives $t\deg_L(b)$ new neighbors. Uniqueness of the root path prevents duplicate counts. A new edge has $t$ choices for the first coordinate of its root clone. An old edge has one old triangle and $t\deg_L(b)$ links, all at the starting point. In a four-clique split $2,1,1$ the singleton edge would determine two old triangles. A split $2,2$ would force a two-cycle in the cyclic order of the types. Larger parts are impossible. The stated two links with a fixed new edge change one coordinate of a block triangle at a time. Each label has a neighbor. Thus connectivity follows first inside each block and then across the lift.

## Optima and strict fractional locality

The packing upper bound counts old edges with capacity one. Equality requires every old edge saturated and no old triangle packed. The Latin shift in the matching construction uses every outgoing old edge once and determines the shift from a new edge by subtraction, even for composite $t$. Weight one half on every old edge attains the same cost for the fractional cover. For the integral cover lower bound, inspection of an assigned old edge fixes the three independent choices $i,j,k_b$. Inspection of a new edge fixes $j,k_b,k_d$ and leaves $i$ free. Both probabilities are $t^{-3}$. Replacing a selected label edge by one endpoint can only decrease the number of selections, so the lower bound at a root is valid. The disjoint maximum independent sets in types zero and one ensure that no block triangle is missed in the attaining cover.

The crucial capacity sum is over a **single point of a single block**. Exactly one of the three edges of each old triangle in that block is in this sum. A link at that point using the block also occurs once. Its other old edge belongs to a different block. Thus its positive weight requires deficits at both blocks. Girth exceeding $2r$ makes every incidence support of at most $r$ deficient blocks a forest. For each component, fixing an uncharged root block lets each link charge one child block. All charges received by a block occur through its one parent point, so the entire charge respects that single capacity sum. The loss is at least the sum of root deficits and hence at least the sum of the componentwise mean deficits after averaging. This is strictly positive for any nonempty support. Zero support leaves every old coordinate one and excludes every link. This allows arbitrarily many changed link variables and arbitrary real weights subject to feasibility.

The value three is a supremum for the ratio to the chosen packing. The constants depend on the requested accuracy. Every local optimum here is maximal, so its edges give the matching universal upper bound. The polynomial argument is correct with the stated degree convention. A usable product equation has width at most the degree bound. Its failure would be an improving exchange dropping fewer than that many selected triangles. Evaluation at the constructed packing therefore supplies a separating functional only for the stated encoding. Adding global comparison inequalities invalidates this witness.

## Odd labels and individual prescriptions

Adding one return traversal on each matching edge contributes exactly one extra visit at every vertex. The resulting blow-up admits the stated odd Hamilton cycle. Each clone permits at most $(qt-1)/2$ links rooted there. Combining this with the old-edge count yields $2\nu\le (3qt-1)Nt^2$. The fixed-sum triangles leave one prescribed hole in each outgoing matching problem. At a label, the incoming negative and outgoing positive residues account for every nonzero residue once. Within each oriented pair the unshifted differences $-2u$ are distinct and nonzero, including when $t$ is odd composite. Translation preserves distinctness relative to the zero pair. The two free offsets for a prescribed link are available because neither endpoint is the exposed label after the matching exchange. The argument also works for $t=1$, when only zero pairs occur. This proves attainment and both single-variable prescriptions.

For context, in an edge-minimal violation, deleting any nonempty set of $m$ edges leaves a packing of size at least $\lceil(2\nu+1-m)/2\rceil$, by minimality and extending a cover by the deleted edges. For $m=2$ this permits avoiding both edges. For $m=6$ it permits prescribing two edge-disjoint triangles by deleting their six edges and then packing them back. In the odd example all maxima saturate the old edges, and only one old triangle can use a given root clone. This verifies both limitations in the companion note.

## Degree-two moments

The two labels in a link remain adjacent after applying the same layer permutation. A block triangle projects to $b,\pi(b),b$. Repeated labels mean repeated copies of a single Boolean variable. A new edge maps to the constant one. Local distributions push forward consistently, including when a subset merges labels or contains constants. The affine moment matrix changes by congruence, and each label has exactly $3Nt^3$ old-edge preimages. The polynomial transfer preserves degree for the stated separate inequalities and square multipliers, using the included bounds $1-g_b\ge0$.

In the forbidden-intersection construction the sign inner product at distance $2p$ is $1-2p/m$. In the independent family the evaluation matrix is the identity because $m<2p$. The binomial comparison follows by taking logarithms of the consecutive ratios and bounding each by $-(2j-1)/(2m)$. The layer tensor keeps the required inner product for both types of label edge. The kernel uses nonnegative weights on two families of sign Gram matrices. Its derivative has its sole real zero at $-\lambda$, the minimum. Since $h\to\infty$ and $h(1-\lambda)\to0$, the resulting $\gamma$ tends to one from below.

The covariance is positive semidefinite. The diagonal and pair bounds give valid Boolean pairs, with zero joint omission on adjacent labels. For triples, a lower bound $p_{ij}+p_{ik}-\beta$ is at most the opposite pair probability by the three-sign inequality and at most either incident pair probability by the pair bounds. The remaining upper bound exceeds this lower bound by $1-2\beta+p_{jk}\ge0$ and exceeds zero by at least $(1-2\beta)^2$. This verifies every comparison in the atom interval. Common pairs already have unique laws, so separate triple choices are consistent.

The constructed objective is a feasible upper bound on $s(G)$. The exact squeeze is

$$
\nu(G)=\tau^*(G)=3|M|/2\le s(G)\le3|M|(1-\beta).
$$

Consequently $s(G)/\nu(G)\to1$. On these examples $\tau(G)/s(G)\ge(1-a/q)/(1-\beta)\to2$. For arbitrary finite simple graphs with triangles, [Krivelevich, Theorem 8, pp. 284–285](https://www.math.tau.ac.il/~krivelev/2.pdf#page=4) gives the other direction since each triangle distribution produces a feasible fractional cover. This proves the exact supremum. It does not determine the finite optimum of the strengthened relaxation. The degree refers to positivity on squares of affine functions. The triple laws are further constraints.

## Prior work relevant to scope

The kernel agrees with the polynomial and tensor method described in [Hatami, Magen and Markakis, Section 4.1, p. 8](https://www.cs.toronto.edu/~avner/papers/IG-l1.pdf#page=8). Two further comparisons would help readers.

* [Gouveia and Pfeiffer, Operations Research Letters 42 (2014), 156–160](https://doi.org/10.1016/j.orl.2014.01.003), [version 3, Section 2 and Theorem 4.4, pp. 3 and 11](https://arxiv.org/pdf/1211.0039v3#page=11), give the upper bound of two for the second theta body of triangle cover. Their second theta body permits squares of quadratic polynomials modulo the vanishing ideal. The present feasibility proof does not include that positivity condition. Their theorem gives an upper bound and their question compares the relaxation with the true packing number.
* [Benabbas, Chan, Georgiou and Magen, FSTTCS 2011, Theorem 1.1 and Definitions 2.4–2.5](https://doi.org/10.4230/LIPIcs.FSTTCS.2011.41) report a vertex-cover gap approaching two with consistent distributions through six variables and the same order of positive semidefinite matrix. Their [Section 5.3, pp. 51–52](https://drops.dagstuhl.de/storage/00lipics/lipics-vol013-fsttcs2011/LIPIcs.FSTTCS.2011.41/LIPIcs.FSTTCS.2011.41.pdf#page=11) uses binary cubes joined at a fixed Hamming distance approaching the dimension. This is relevant to stronger label inputs. Flipping a fixed set of coordinates of the prescribed cardinality is an involution pairing adjacent vertices within each component. Distances above two thirds of the dimension forbid a triangle, since each coordinate contributes at most two to the sum of the three distances. The vertex-cover input through six variables is external and was not independently rebuilt here. The present proof for triples is self-contained apart from the universal upper bound.

These source comparisons are bounded checks on 24 December 2026. Web-index queries included `"Tuza" "triangle covering" integrality gap "SDP"`, `"semidefinite approach" "triangle" Ki-cover problem`, `"Vertex Cover" "Sherali-Adams" "SDP" Charikar`, `site:github.com "Tuza" "local optimality" cover triangles high girth packing` and `site:x.com "Tuza" "triangle packing" "exchange" local search`. The GitHub query returned related packing-witness work. The X query returned no hits. Index coverage is incomplete. No matching simultaneous construction was identified in this check.

## Reproduction

Use Python 3.10 or newer with assertions enabled. I used Python 3.13.5. From the directory containing the proposed construction, run

```sh
python3 -B verify.py
python3 -B auxiliary.py
python3 -B find.py
python3 -B review/recheck.py
```

The first two commands matched the recorded outputs. The first line of the search recovered the supplied residues. The [independent script](recheck.py) uses only the standard library and imports no producer code. It gave

```text
Cyclic lift N=8191 alpha=5 maximum_sets=16 closed_block_walks=96 closed_link_walks=720
C4 t=2 vertices=492 edges=7872 triangles=9184 M=1312 maximum=1968 rooted_supports=16400
C5 t=3 vertices=1593 edges=47790 triangles=79650 M=7965 maximum=11682 rooted_supports=51625
C5 square K2 h=1 beta=9/64 psd_size=11 projected_triples=286
C5 square K2 h=2 beta=243/1408 psd_size=11 projected_triples=286
C5 square K2 h=3 beta=729/5312 psd_size=11 projected_triples=286
```

For the supplied cyclic lift I enumerated all label subsets and all directed three-step residue sums closing at zero, before cloning. Each walk count fixes the initial residue. Only the intended block and link patterns occur. Distinct voltages prevent repeated blocks on point pairs and a six-cycle would give a forbidden three-block walk. Thus the finite argument uses girth at least eight plus direct classification, independently of the girth-twelve exclusion in the infinite family.

For the two smaller cycle label graphs I built every clone and edge, intersected full neighbor sets, checked degrees, cover hits, connectivity and four-clique exclusion, and verified the attaining packings. For every connected support of at most three blocks and each possible root I searched for one point per other block that would cover every permitted link pair. Disconnected supports separate by components. The odd case also checks that the union of 45 full maximum packings contains every triangle and their intersection is empty. These smaller examples exercise the construction without a small independence ratio.

For the moment tests I used a five-cycle of cyclic shifts of the alternating sign word of length five and took its Cartesian product with a two-vertex edge, tensoring the signs as in the proposal. I checked the full eleven-index matrix by exact rational elimination. I used the upper endpoint of the triple interval, reconstructed atoms by inclusion-exclusion and verified every projected pair on all multisets of three indices, including constants and repetitions. These are finite consistency checks. The asymptotic conclusions rely on the arguments above.
