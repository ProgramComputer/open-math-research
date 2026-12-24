# Source and method screen for local exchanges and cover moments

24 December 2026. This is an approach to [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), with the existing [target assessment](https://github.com/ProgramComputer/open-math-research/blob/research/topics/tuza/eligibility.md). The notes are proposals pending review, with no priority, publication or formal verification claim.

## Scope and decision

Zsolt Tuza, [A conjecture on triangles of graphs](https://doi.org/10.1007/BF01787705), *Graphs and Combinatorics* **6** (1990), 373–380. The issue's eligibility record checked the publisher abstract. Direct access to that abstract failed on this pass, including HTTP 503 from the publisher. In its stated formulation, if a simple graph has at most $k$ edge-disjoint triangles then some set of at most $2k$ edges meets all triangles. This is equivalent to $\tau\le2\nu$ by setting $k=\nu$. See also [Krivelevich, Conjecture 1, p. 282](https://www.math.tau.ac.il/~krivelev/2.pdf#page=2) and [Vuong, p. 1](https://arxiv.org/pdf/2612.12882v1#page=1).

The relevant threshold is a proof of an integral cover bound from the actual maximum packing size for all finite simple graphs. [Vuong, arXiv:2612.12882v1, Theorem 1, p. 2](https://arxiv.org/pdf/2612.12882v1#page=2) reports $8/3$ using a maximum packing and two auxiliary packings with lexicographic optimization. This screen did not recheck that proof. Our separating packing is not maximum. Our examples do not refute any bound for maxima.

* **What changes?** Replacing maximum cardinality by a fixed radius test would give a polynomial search route for an integral cover bound, since no exchange of bounded size is needed after local search terminates. The proposed sharp [obstruction](README.md) shows precisely why a bound below three needs additional information. Even checking that each triangle is present in some optimum is [insufficient](odd.md).
* **What to test quickly?** Translate a conflict system of large girth into the complete triangle list of a simple graph while making all covers expensive. Check the direction of the inequalities. Then ask whether actual distributions on triples and degree-two positivity suffice for a uniform improvement in rounding the fractional cover. The [moments argument](moments.md) blocks this too, on the same family.
* **Review point.** Stop this local route when a family rules out every fixed exchange radius. The next useful comparison would preserve the stronger simultaneous conditions on maximum packings in minimal counterexamples, such as avoiding two specified edges. Running larger examples does not address this. Neither argument rules out a proof that uses a global maximum, a distinguished choice among local optima, or a packing and a cover coupled by stronger constraints.

## Source comparisons

* [Hurkens and Schrijver, SIAM J. Discrete Math. 2 (1989), 68–72](https://doi.org/10.1137/0402008). Their published abstract gives sharp bounds on set systems of bounded multiplicity in which all small subfamilies have distinct representatives. For a comparison packing, take one set per comparator triangle, consisting of all current packing members meeting it. Each member is in at most three sets because the comparator is edge-disjoint. A Hall violation would yield an augmentation. Their packing comparison does not supply a lower bound on the minimum integral cover in an actual graph. The high-girth idea for local packing gaps is classical. [Cygan, FOCS 2013, Section III](https://ieee-focs.org/FOCS-2013-Papers/5135a509.pdf) considers logarithmic exchanges of bounded pathwidth. Our constants do not exclude such exchanges at a sufficiently large logarithmic radius.
* [Chalermsook, Khuller, Sukprasert and Uniyal, arXiv:2001.00257v2, Theorem 2, p. 4](https://arxiv.org/pdf/2001.00257v2#page=4) study multiplicity at least two. In our family, assigning half to every old edge already gives a fractional cover and double-covering by buying each old edge once costs $3|M|$. These relaxations do not give the integral cover bound tested here.
* [Hoory, On the Girth of Graph Lifts, arXiv:2401.01238v3, Theorem 1.1, p. 2](https://arxiv.org/pdf/2401.01238v3#page=2) gives the order estimate for lifts. The base $K_{3,q}$ is checked explicitly in the [proof](README.md#construction). [Erdős, Graph Theory and Probability](https://doi.org/10.4153/CJM-1959-003-9) is the classical source of the alteration method. The elementary argument is included.
* [Baron and Kahn, arXiv:1408.4870v2, p. 1](https://arxiv.org/pdf/1408.4870v2#page=1) get ratios arbitrarily close to two in dense graphs. Our ratio against the true maximum is not the new obstruction. We compare a small local optimum with the minimum unrestricted integral cover on the same graph, which is sparse at fixed parameters.
* [Krivelevich, Discrete Math. 142 (1995), 281–286](https://doi.org/10.1016/0012-365X(93)00228-W), [Theorem 8, pp. 284–285](https://www.math.tau.ac.il/~krivelev/2.pdf#page=4), bounds the integral cover by twice the fractional cover, giving the upper bound for the cover relaxation. Theorem 7 bounds the fractional packing in terms of the integral packing, a different direction.
* [Frankl and Wilson, Intersection theorems with geometric consequences, 1981](https://doi.org/10.1007/BF02579457), [Kleinberg and Goemans, 1998](https://doi.org/10.1137/S0895480195287541), [Charikar, STOC 2002](https://doi.org/10.1145/545381.545462), [Hatami, Magen and Markakis](https://doi.org/10.1137/070700103), especially the [author copy, Section 4.1, p. 8](https://www.cs.toronto.edu/~avner/papers/IG-l1.pdf#page=8). The forbidden-intersection and semidefinite tools are prior work. Our proof derives the parameters directly and uses an automorphism to pull the moments back to all triangles while retaining the independent local packing obstruction. A cone over a triangle-free graph already transfers vertex cover costs by replacing each selected base edge by a spoke. The unrestricted gap by itself should therefore not be interpreted as a new vertex cover lower bound. The simultaneous properties and the precise transfer are the focus.

## Bounded searches

Web-index queries on 24 December 2026 included the following.

```text
Tuza's conjecture triangle packing local search local optimum packing triangle transversal 2 ν
sum of squares hierarchy local optimality covering set packing pseudoexpectation no augmenting paths matching degree lower bound
"Tuza" "locally optimal" triangle packing covering factor 3 local improvements no short augmenting exchange
"Tuza" "local search" "triangle" cover "high girth" packing maximum local gaps approximation edge-disjoint triangles 2026
Hurkens Schrijver 1989 lower bound local searches set packing k /2 girth pdf theorem 2 maximum packing gap
high girth regular multipartite uniform hypergraph high girth covering graphs upper bound Moore bipartite indegrees Erdos Sachs graph lifts girth logarithmic
"triangle edge cover" semidefinite integrality gap Tuza Charikar hitting all triangles "vertex cover"
"triangle transversal" "semidefinite" integrality gap 2 triangle edge deletion vertex cover Frankl Wilson Tuza cone
site:github.com "Tuza" "local search" triangle packing covering Hurkens high girth
site:gist.github.com "Tuza" packing "local optimum" exchange girth
site:x.com "Tuza" "triangle" "local search" packing cover exchange
site:x.com "triangle packing" "Hurkens" "girth" local improvement
site:x.com "Tuza" "semidefinite" packing covering integrality gap
site:github.com "Tuza" "Kleinberg" "Charikar" triangle cover SDP moments ratio two
```

Searches returned no matching full resolution or matching simultaneous construction. [Magicalliuning's terminal obstruction](https://gist.github.com/Magicalliuning/e816764b9932965a35a77b16e3cb117b/b45209425a838b133a74bd9b9511257d0706bca9) concerns joint maximum witnesses and is relevant to the next question. The targeted X queries returned no results. These were index searches only, with incomplete coverage of posts, code and gists. No conclusion about novelty follows.
