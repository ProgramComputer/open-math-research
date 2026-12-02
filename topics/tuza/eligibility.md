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
- [Neon announcement](https://x.com/miu21590/status/2126783054710456706), dated 2026-11-28, describes new Tuza records, not factor two. Its indexed excerpt mentions $39/14$, which is greater than two. No underlying argument link appeared in the retrieved post; the record is an **unverified announcement** pending further source tracing.

No novelty is claimed for a theorem or computation at screening time. Repeat GitHub and X searches before any such claim.

## Attack and review point

The aim remains a full proof or disproof of the original claim. The immediate bottleneck is whether the known local reducibility framework can be extended rather than merely tabulated at more graph orders.

1. **What changes if we succeed?** A general factor-two inequality closes the sharp gap between triangle packing and transversal size. A uniform local reduction theorem would supply a mechanism usable beyond the recent bounded-degree proofs. Resolving only degree eleven is partial progress, not the original conjecture.
2. **What can we learn quickly?** Classify the subcubic eleven-vertex link obstruction using the exact WKE matching/vertex-set predicate from the primary source. Determine whether non-WKE links are genuinely new or reduce to the Petersen/bridged-diamond exceptions. Then test whether the new obstruction can occur consistently as neighboring vertex links, or admits a local packing/cover certificate.
3. **When do we move on?** After this one finite census and a structural proof attempt. Continue only if it yields a uniform reduction, a sharp structural obstruction, or a feasible finite reduction of an unresolved case. A larger table alone does not justify another enumeration. Do not formalize an externally settled degree range or routine examples. Do not describe a program's exhaustive output as Lean/Rocq verification.

**Next unresolved question / owner:** this session's main agent will determine the exact non-WKE subcubic links on eleven vertices and their ambient compatibility. An independent source-audit agent is tracing recent announcements; it does not own a duplicate proof attempt.

## Post-computation novelty check

On 2026-12-02 searched `Tuza conjecture "every edge" "three triangles"`, `Tuza conjecture "codegree" "3" "11"`, `"Tuza" "subcubic" "eleven"`, and `"Tuza" "each edge" "at most 3"`; GitHub issue search `"Tuza" "codegree"` returned no issues. Indexed X search `site:x.com "Tuza" "eleven" OR "codegree" OR "subcubic"` returned unrelated results. No exact earlier theorem was located. This is bounded search evidence, not a priority claim. Kandasamy §3.1 contains the inherited degree-ten subcase, its diamond argument, and Petersen-pair reduction. The new candidate contribution is the one-order extension of the finite link classification and its consequence for the intersection of maximum degree eleven and maximum edge-codegree three. An independent source audit is also checking other formulations and recent announcements.

## Local-lemma and method-obstruction checks

Also searched on 2026-12-02: `site:github.com "Tuza" "octahedral" "eleven"`, GitHub issue query `"Tuza" "octahedral"`, and `site:x.com "Tuza" "K12" OR "octahedral" OR "degree eleven"`. No relevant earlier argument was returned. Complete-graph pair searches were `"Tuza" "K12" "reducible"`, `"Tuza" "complete graphs" "reducible pair"`, and `"Puleo" "reducible" "complete graph"`. They found Gupta’s antecedent singleton obstruction but no exact pair statement. These indexing limits preclude a priority assertion. The mathematical contributions have explicit independent-review statuses in their respective documents.
