# Verification of the six-degenerate case

24 December 2026. ProgramComputer with OpenAI Codex assistance.

[Theorem 1 and Corollary 2](paper.pdf#page=1) give a necessary condition on an edge-minimal violation without isolated vertices and prove the inequality for every six-degenerate graph. This is partial progress on [Tuza’s conjecture](https://link.springer.com/article/10.1007/BF01787705#Abs1). The proof uses no computational certificate. **Formal verification — ⬜ None.** No Lean or Rocq theorem is claimed.

## Review and revisions

A fresh agent independently reviewed the anonymized manuscript *Removing the vertices of degree five in Tuza’s conjecture* on 24 December 2026. The [report](review.md) identifies that version by its SHA-256 digest. The reviewer compared the definitions with Tuza’s statement, checked the hypotheses of the local lemmas and read the packing, cover and degeneracy arguments. The review found no mathematical gap. Its exploratory enumerations play no role in the proof.

The [revised manuscript](paper.tex) keeps the same theorem and argument. The revisions address the review as follows.

* [Section 2](paper.pdf#page=2) defines the link and spells out minimality, robustness and irreducibility. The missing matching cannot have size two. The closed-neighborhood comparison concerns distinct vertices. Lemma 3 gives the surviving edge set $C\cup E(F)$ and separates the exterior cover from the remaining choices.
* [Section 3](paper.pdf#page=3) explicitly chooses $u\in V(G-D)$, where $D$ consists of all degree-five vertices. The bound of six applies to the degree of $u$ in $G-D$.
* [Section 4](paper.pdf#page=4) checks the packing for every allowed intersection pattern. [Section 5](paper.pdf#page=5) gives the forbidden-pair rule, proves the nonedge bound and compares all five costs with the available budgets.
* The introduction and Lemma 4 credit the earlier single-vertex argument. The manuscript also identifies the earlier deletion argument and the previously reduced configuration with three four-sets. It makes no priority claim.

## Sources and scope

1. Zsolt Tuza’s [published abstract](https://link.springer.com/article/10.1007/BF01787705#Abs1) asks for a cover of size at most $2k$ whenever every packing has size at most $k$. Setting $k=\nu(G)$ gives the inequality in the paper. Its [reference 7](https://link.springer.com/article/10.1007/BF01787705#ref-CR7) credits the Eger 1981 problem, *Finite and Infinite Sets*, p. 888. We checked the abstract and bibliography. We did not use the paywalled body or directly inspect the earlier proceedings page.
2. [Puleo, v3, §2, pp. 4–6](https://arxiv.org/pdf/1308.2211v3#page=4) gives Definition 2.1 and Lemmas 2.2, 2.6 and 2.7(a,b,e). [Botler, Fernandes and Gutiérrez, v2, Lemma 3.3, p. 4](https://arxiv.org/pdf/2002.07925v2#page=4) gives the overlap condition. The local lemmas need none of the bounds on average degree or treewidth used in their class theorems. The [bibliography](paper.pdf#page=6) gives both journal DOIs and the preprint versions used for numbering.
3. [AI Math Experiments, 17 November 2026, Appendix B.D2, B.D.A.3](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/papers/tuza-1-26-synthesis/main.md#L2227-L2260) deletes degree-five vertices in the five-degenerate case. [Botler, Fernandes and Gutiérrez, Figure 4, p. 8](https://arxiv.org/pdf/2002.07925v2#page=8) reduce the three four-sets on a seven-clique, as [DannyExperiments observed](https://github.com/DannyExperiments/tuza-max-average-degree-7.5/blob/915f11c9b8153eed393c8a6b22e5971abf5cc4cf/canonical/low-vertex-reductions.md).
4. The 12 December 2026 working paper [shared by Ruilin Shi](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/README.md) has no byline. Its [Lemma 3.3, p. 9](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L505-L545) uses a residual cover and a perfect matching at a single vertex. The [first failure in §2, p. 4](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L140-L151) concerns both the inequality and an equality classification. Here a cover within budget already contradicts a strict violation, so we reprove the single-vertex step using only the inequality on smaller subgraphs. The argument for several neighbors uses Lemma 5 of the present manuscript.

The [reviewer’s search record](review.md#priority-and-limits-of-the-search) gives dated searches and indexing limits, including GitHub and X. The general conjecture remains open. This result gives no equality classification.

## Reproduce the checks

Use Python 3.10 or later, Tectonic 0.17.0 with its default bundle, curl and internet access. Run from the repository root.

1. Check the reviewed files, topic links and scope, then compare the PDF with a clean build.

~~~sh
python3 shared/manuscripts/check.py --build topics/tuza/six-degenerate/paper.tex
~~~

2. Check the manuscript’s external links.

~~~sh
python3 shared/manuscripts/check.py --links topics/tuza/six-degenerate/paper.tex
~~~

Expect a PASS line for each command and HTTP 200 for all eleven URLs. The [review record](paper.review.json) binds the checked source, PDF, landing page, review and verification record. The [shared checker](../../../shared/manuscripts/README.md) also rejects missing inputs, unresolved references, missing glyphs and overfull boxes.

Both checks passed with Python 3.13.5 and Tectonic 0.17.0. The clean build matched the six-page PDF byte for byte. All pages were rendered and inspected, including the final table and bibliography. The eleven external links embedded in the PDF matched the URLs in the LaTeX source. These checks concern the publication files. The mathematical verification is the independent reading recorded above.
