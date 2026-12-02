# Tuza: target eligibility, 2 December 2026

## Decision and original statement

Eligible for an original investigation of the **general** conjecture. No full resolution was located in the bounded searches below. Reported external partial results are credited and excluded from duplicate proof attempts. This is a search record, not a claim that every source has been searched or every external argument independently verified.

For a finite simple undirected graph $G$, let $\nu(G)$ be the largest cardinality of a collection of pairwise edge-disjoint triangles, and let $\tau(G)$ be the smallest number of edges whose deletion eliminates all triangles. The target is

$$
\tau(G)\leq2\nu(G)\quad\text{for every finite simple graph }G.
$$

**Primary source checked:** Zsolt Tuza, *A conjecture on triangles of graphs*, Graphs and Combinatorics **6** (1990), 373–380, [DOI](https://doi.org/10.1007/BF01787705). The author's publisher-hosted abstract explicitly states the equivalent formulation with at most $k$ edge-disjoint triangles and a transversal of size at most $2k$. The full article is paywalled; no conjecture number or exact interior page was inferred. Its bibliography credits Tuza's contribution to *Finite and Infinite Sets*, Colloq. Math. Soc. János Bolyai **37** (1984), p. 888, from the 1981 Eger meeting. The 1984 page was not independently retrieved.

## Prior repository work and ownership

Surveyed public `research` tree `cb6123b6f095874927d69d60f8787618a9c4212a` and all seven open/closed issue records returned by `gh issue list --state all --limit 300`, on 2026-12-02. Existing topics: balanced arrays; Catalan-word peaks; Eulerian matrix squares; long-cycle descents and excedances; ordered large blocks; prism splitting; ribbon matroids. The local checkout also contains two-row transportation work. Issues #1, #2, #3, #4, #133, #165 and #215 include those topics and a deferred Zeil timetabling screen. Tuza does not overlap them.

The separate session owns all existing topics and their audits. This session owns new-topic selection and this Tuza investigation. It uses isolated worktree `review/tuza-local-obstructions` based on public `research`; the pre-existing dirty checkout and its untracked files were preserved. Public research already existed before this investigation; no private history was carried onto the new branch.

## Candidate comparison

| Candidate | Scientific value | Gate decision |
|---|---|---|
| Brouwer's Laplacian eigenvalue-sum conjecture | Major spectral extremal inequality | Do not pursue: a [2026 primary follow-up](https://arxiv.org/abs/2607.03388v2) explicitly reports Kothari–Tudose's proof and treats equality. Resolution reported; no independent audit undertaken here. |
| Bunkbed conjecture | Fundamental percolation comparison | Do not pursue: Gladkov–Pak–Zimin's [published disproof](https://doi.org/10.1073/pnas.2420725122), also [arXiv:2410.02545](https://arxiv.org/abs/2410.02545), already gives a counterexample. |
| General Tuza conjecture | Sharp integral packing/transversal theorem, relevant to approximation and extremal graph theory | Select: precise, long-standing, still described as open in recent primary work, with a concrete finite obstruction to the available reduction method. |

## Literature and alternative formulations

Checked terms include `Tuza triangle packing covering`, `triangle transversal`, the equivalent triangle-free edge deletion formulation, and the older $\rho_0\leq\alpha_1$ formulation described in Gupta §1. No full proof or disproof was located.

- [Puleo (2015)](https://doi.org/10.1016/j.ejc.2015.03.006), also [arXiv:1308.2211](https://arxiv.org/abs/1308.2211), establishes the strict maximum-average-degree bound below seven and introduces the reducibility framework.
- [Gupta (2026), arXiv:2608.06538v1](https://arxiv.org/html/2608.06538v1), Theorem 1.3, reports the maximum-degree-seven result, with explicit local certificates. It identifies why singleton reductions can fail.
- [Kandasamy (2026), arXiv:2610.15269v1](https://arxiv.org/html/2610.15269v1), Theorem 1.1, reports the maximum-degree-ten result, supported by [code](https://github.com/Amkan2026/tuza-degree-ten) (latest observed commit `01fbd3dac21424435d132a737767ddbe94157d19`). Section 6 explicitly identifies subcubic links on eleven vertices, disconnected links and larger outside-edge cover costs as obstacles to the next degree. **External proof reported; independent check pending.** No duplicate proof effort on degree at most ten is planned.
- [Liu–Zeng (2026), arXiv:2610.15539](https://arxiv.org/abs/2610.15539), Conjecture 1.1, repeats the general claim as open. Theorem 1.3 concerns sufficiently large graphs with $e(G)\geq n^2/4-cn$ for fixed $c<2$, rather than every graph. Proposition 1.2 shows why *all* fixed $c$ would suffice for a full resolution. The paper cites fractional and random-graph results; none is a substitute for the integral claim on all graphs.
- [Kandasamy §1](https://arxiv.org/html/2610.15269v1#S1) cites Kahn–Park's random-graph theorem, which studies the same factor-two obstacle in a different regime. [Guruswami–Sandeep](https://doi.org/10.1137/23M1570351) connect generalized Tuza inequalities with hypergraph vertex-cover approximation. These explain uses of the packing/transversal relationship; no operational performance claim is made here.

## GitHub and X checks

Search date: **2026-12-02**. Search-index results are bounded and incomplete. Public GitHub issues and source pages were read where identified. X post retrieval succeeded for the two specific posts below; this does not establish comprehensive coverage of X.

Queries:

- Web: `Brouwer Laplacian eigenvalue sum conjecture counterexample 2025 2026`; `bunkbed conjecture counterexample Gladkov Pak Zimin 2024 2025`.
- Web: `Tuza conjecture triangle packing covering open 2025 2026 fractional`; `"Tuza" "1990" "373" conjecture pdf`; `"Tuza" conjecture "Puleo" reducible set pdf`.
- GitHub-indexed web: `"Tuza" conjecture proof counterexample site:github.com`; GitHub CLI issue search `"Tuza"`, first 40 results.
- Degree variants: `"Tuza" "maximum degree" "eight" OR "8" 2026`; `"Tuza" "maximum degree" "11" OR "twelve" OR "eleven" conjecture`.
- X-indexed web: `site:x.com "Tuza" conjecture proof`.

Relevant findings:

- [External issue 312](https://github.com/1337isnot1337/solved-conjectures/issues/312) and its two comments explicitly describe conditional packing/matching bounds, not a full proof. The later comment gives $K_7$ as an obstruction to that approach. Do not repeat the anchored-block/matching-deficiency approach without reading those arguments.
- [External issue 9524](https://github.com/the-omega-institute/trureturing/issues/9524) names degree eight as its frontier based on an older search. The later degree-ten paper supersedes that frontier description; the issue is not evidence that degree eight remains open.
- [Épi announcement](https://x.com/my_cat_can_code/status/2099995008309006676), dated 2026-09-15, expressly claims a *special case*, not a full solution. No underlying argument link was returned in the retrieved post. A full-resolution claim must not be inferred from it.
- The [November 28 announcement](https://x.com/miu21590/status/2126783054710456706) is traceable to the authors’ [experiment report](https://octopus-os.si/experiments/octopus-autonomous-researcher/) and [pinned theorem declaration](https://github.com/octopus-sios/math-killer/blob/60af2c913a682fe0e1480137f186501cf98fdf38/lean/Conjectures/TuzaConjecture.lean#L4774). The statement `tuza_bound_39_14_standard` gives $14\tau(G)\le39\nu(G)$, a factor strictly greater than two. We inspected the source statement; its Lean build and proof dependencies were not replayed. This bound leaves the original claim open.

No novelty is claimed for a theorem or computation at screening time. Repeat GitHub and X searches before any such claim.

## Attack and review point

The aim remains a full proof or disproof of the original claim. The immediate bottleneck is whether the known local reducibility framework can be extended rather than merely tabulated at more graph orders.

1. **What changes if we succeed?** A general factor-two inequality closes the sharp gap between triangle packing and transversal size. A uniform local reduction theorem would supply a mechanism usable beyond the recent bounded-degree proofs. Resolving only degree eleven is partial progress, not the original conjecture.
2. **What can we learn quickly?** Classify the subcubic eleven-vertex link obstruction using the exact WKE matching/vertex-set predicate from the primary source. Determine whether non-WKE links are genuinely new or reduce to the Petersen/bridged-diamond exceptions. Then test whether the new obstruction can occur consistently as neighboring vertex links, or admits a local packing/cover certificate.
3. **When do we move on?** After this one finite census and a structural proof attempt. Continue only if it yields a uniform reduction, a sharp structural obstruction, or a feasible finite reduction of an unresolved case. A larger table alone does not justify another enumeration. Do not formalize an externally settled degree range or routine examples. Do not describe a program's exhaustive output as Lean/Rocq verification.

## Source-screen correction, 2 December 2026

The initial subcubic search emphasized maximum degree and missed the formulations “book number” and “maximum average degree”. The degree-ten article points to a verification archive that includes a stronger supplementary paper. The supplementary text `outputs/tuza_mad45_4_book3_proof.txt` explicitly states the bound $\mathrm{mad}(G)\le45/4$ at book number at most three and gives the same complete order-eleven census, including the subdivided bridge exception. The later density theorem gives $\mathrm{mad}(G)\le25/2$ in this case. Maximum degree eleven implies both density conditions, and with no four-triangle edges the additional overlap condition holds. We compared the statements and finite tables with the originals; independent checking of the broader external proofs is pending. [Kandasamy’s pinned verification archive](https://github.com/Amkan2026/tuza-degree-ten/blob/01fbd3dac21424435d132a737767ddbe94157d19/archive/verification.zip) · [Tsujimura, arXiv:2611.11128v2, Theorem 1.1 and §1.1](https://arxiv.org/html/2611.11128v2#S1)

Both the census and its graph consequence are replications. We stopped this approach and retained its artifacts for provenance. The general conjecture remains eligible. In the two active codegree-four configurations, the subgraph of four-triangle edges has a vertex of degree at least three: six spokes at the octahedral center, or a clique on four vertices in the diamond core. Thus neither local configuration belongs to the restricted-overlap classes in Tsujimura's Theorems 1.1 and 1.2.

## Local-lemma and method-obstruction checks

Also searched on 2026-12-02: `site:github.com "Tuza" "octahedral" "eleven"`, GitHub issue query `"Tuza" "octahedral"`, and `site:x.com "Tuza" "K12" OR "octahedral" OR "degree eleven"`. No relevant earlier argument was returned. Complete-graph pair searches were `"Tuza" "K12" "reducible"`, `"Tuza" "complete graphs" "reducible pair"`, and `"Puleo" "reducible" "complete graph"`. They found Gupta’s antecedent singleton obstruction but no exact pair statement. These indexing limits preclude a priority assertion. The mathematical contributions have explicit independent-review statuses in their respective documents.

The diamond check included the expressions “diamond common neighborhood”, “K6 minus an edge”, “booksize four”, “triangle-overlap cores”, Kandasamy and Tsujimura, with GitHub and X domain searches. A [GitHub issue on subcubic graphs](https://github.com/We-Solve/research/issues/157) discusses diamonds as triangle blocks when the graph itself has maximum degree three. Kandasamy’s codegree-four scripts use both a common-core graph and private side data for endpoints of degree at most ten. The endpoint-component bound and two core templates in [the diamond reduction](diamond-neighborhood.md) cover the degree-eleven case. No priority assertion is made. The current owner and review point are in [the active research note](next-step.md).

The follow-up four-edge search used “Tuza” with “paw”, “triangle with a pendant edge”, “four-cycle”, “common neighbors”, “maximum degree eleven” and “codegree four”, including GitHub and indexed X results. Gupta’s and Kandasamy’s smaller-degree catalogues use local certificates. The six core choices and private-triangle costs in the four-cycle result, and the shared contact triangle in the paw result, are credited here only as independently checked constructions for this investigation. No priority claim is made. [Gupta’s catalogue](https://github.com/agupta/tuza-maximum-degree-seven) · [Kandasamy’s verification files](https://github.com/Amkan2026/tuza-degree-ten)

On 2 December 2026 the three-edge search included “Tuza”, “triangle transversal”, “book number four”, “maximum degree eleven”, “five clique”, “K5”, “star”, “path” and “reducible configurations”. A GitHub issue search for `"Tuza" "book number" "eleven"` returned no matches. Indexed GitHub and X domain searches for Tuza, degree eleven, clique and codegree four located no matching reduction. The published sufficient conditions in Kandasamy’s Theorem 1.1 and Tsujimura’s Theorem 1.1 use additional global degree or overlap hypotheses. In the proposed five-clique obstruction, at least three four-triangle edges meet every clique vertex, outside Tsujimura’s restricted overlap condition. These searches give no basis for a priority claim. The local arguments use the endpoint-neighborhood approach of the earlier maximum-degree papers. [Kandasamy’s source](https://arxiv.org/html/2610.15269v1#S3.SS3) · [Tsujimura’s source](https://arxiv.org/html/2611.11128v2#S1)

The path-plus-isolate search on 2 December 2026 used “triangle transversal”, “three-vertex path”, “book number four”, “edge neighborhoods”, “degree eleven”, and “Erdős 167”, including GitHub and indexed X queries. The GitHub search also included `"Tuza" "path" "codegree"`. The related public degree-seven investigation and Kandasamy’s degree-ten papers concern smaller-degree endpoint catalogues. We located no preceding account of this four-type compatibility reduction in those searches. X coverage was limited to indexed results. No priority claim is made. [Gupta’s catalogue](https://github.com/agupta/tuza-maximum-degree-seven) · [Kandasamy’s degree-ten paper, §4](https://arxiv.org/html/2610.15269v1#S4)

The independent-neighborhood theorem was compared with the alternative formulations “book number four”, “each edge in at most four triangles”, “triangle-overlap core” and “edge-regular triangle packing”. We searched GitHub issues and indexed GitHub/X pages with Tuza, $K_4$-free graphs, codegree four and degree eleven. The searches returned the existing degree-ten and restricted-overlap arguments and articles on triangle graphs. Munaro’s Theorem 3 requires each triangle to share at most two edges. Tsujimura’s Theorem 1.1 restricts the entire subgraph of four-triangle edges. A complete tripartite graph with three parts of size four illustrates the distinction: all four-common sets are independent, all three edges of every triangle are shared, and the four-triangle edges form a single large component. Kandasamy’s verification archive also includes a reduction for order-five link components at book number four. We credit it as a local predecessor; the proof here handles links through order eleven and proves a graph-class inequality. No search establishes priority, and direct X coverage was limited. [Munaro, Theorem 3](https://pureadmin.qub.ac.uk/ws/portalfiles/portal/186487135/manuscript.pdf) · [Tsujimura, §1](https://arxiv.org/html/2611.11128v2#S1) · [Kandasamy’s pinned supplement](https://github.com/Amkan2026/tuza-degree-ten/blob/01fbd3dac21424435d132a737767ddbe94157d19/archive/verification.zip)

The completed graph class has maximum degree eleven and book number at most four, with unrestricted overlap. On 2 December 2026 we checked the degree-ten primary paper, its pinned supplemental archive and the density/overlap paper against this exact statement. The earlier GitHub issue and indexed GitHub/X searches in this note included “book number four”, “degree eleven”, “each edge in at most four triangles” and triangle packing/transversal terminology. The located sources cover maximum degree ten, book number three under a density restriction, or restricted overlap among four-triangle edges. We found no source in those searches settling this entire class and make no priority assertion. [Degree-ten primary paper](https://arxiv.org/html/2610.15269v1#S3.SS3) · [Pinned archive](https://github.com/Amkan2026/tuza-degree-ten/blob/01fbd3dac21424435d132a737767ddbe94157d19/archive/verification.zip) · [Density and overlap](https://arxiv.org/html/2611.11128v2#S1)

For the higher-codegree stage, searches on 2 December 2026 included Tuza, “book number five”, six-clique, separate pages, true twins, no private vertices, packing, triangle transversal, degree eleven and nearly complete blocks. Indexed GitHub and X searches included Kandasamy and the degree-eleven and clique formulations. Gupta’s degree-seven catalogue and Kandasamy’s degree-ten paper were relevant earlier endpoints. Kandasamy’s Lemma 4.6 uses a common graph whose maximum degree becomes at most two after deleting one vertex, and Lemma 4.8 treats an eleven-vertex dense block under maximum degree ten. The present packages compare each actual hypothesis and credit the earlier constructions. The searches provide no priority guarantee. [Kandasamy, §4.1](https://arxiv.org/html/2610.15269v1#S4.SS1) · [Kandasamy, §4.3](https://arxiv.org/html/2610.15269v1#S4.SS3) · [Gupta’s verification files](https://github.com/agupta/tuza-maximum-degree-seven)
