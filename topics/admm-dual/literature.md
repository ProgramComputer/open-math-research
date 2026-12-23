# Prior work on the last ADMM dual value

The initial search and a second search after the proposed proof were both conducted on 23 December 2026 for [issue #624](https://github.com/ProgramComputer/open-math-research/issues/624). Neither identified an earlier proof or counterexample for the published dual objective inequality. This finding is limited to the material accessible on that date.

## Published question

Moslem Zamani, Hadi Abbaszadehpeivasti and Etienne de Klerk, [The exact worst-case convergence rate of the alternating direction method of multipliers](https://doi.org/10.1007/s10107-023-02037-0), *Mathematical Programming* **208** (2024), 243–276, published online 26 December 2023. The target is the **first** unnumbered inequality after Example 3 in [§3, p. 261](https://link.springer.com/content/pdf/10.1007/s10107-023-02037-0.pdf#page=19).

For Algorithm 1, [Theorem 3, equation (19), p. 255](https://link.springer.com/content/pdf/10.1007/s10107-023-02037-0.pdf#page=13) bounds the final dual error by $\Delta/(4Nt)$ when the second block is convex. Here $\Delta=\Vert \lambda^0-\lambda^\star\Vert^2+t^2\Vert B(z^0-z^\star)\Vert^2$. The conjecture retains $N\ge4$ and $0\lt t\le c_1$. With both blocks strongly convex relative to their constraint maps, with positive moduli $c_1,c_2$, it asks for

$$
D(\lambda^\star)-D(\lambda^N)\le
\frac{\Delta}{4Nt+2c_1c_2/(c_1+c_2)}.
$$

The authors report numerical tests. Their second inequality concerns the primal feasibility residual, treated separately in [issue #591](https://github.com/ProgramComputer/open-math-research/issues/591) and the [archived residual proof](https://doi.org/10.5281/zenodo.25532815).

The [first preprint, 20 June 2022, p. 18](https://arxiv.org/pdf/2206.09865v1#page=18), uses ordinary strong convexity, scales each modulus by the squared operator norm of its constraint map, and invokes [Theorem 3, p. 9](https://arxiv.org/pdf/2206.09865v1#page=9) with $N\ge2$. [Version 4, 24 May 2023, p. 19](https://arxiv.org/pdf/2206.09865v4#page=19), agrees with the published relative convexity formulation. The published question leaves the shorter horizons outside its scope.

## Closely related bounds

- [Abbaszadehpeivasti and Zamani, §5, Conjecture 2 in the PDF](https://arxiv.org/pdf/2509.06676v2#page=11) study the objective at the last second proximal output of Douglas–Rachford splitting. [Liu and Hu, Theorem 1, equation (2)](https://arxiv.org/pdf/2612.01305v1#page=2) give the bound $R^2/(4\gamma N)$ at unit relaxation, where $R$ is the distance from the initial state to a fixed point associated with a minimizer. Their class allows a nonsmooth second term.
- [Yifan Wang, version 1.0.0](https://github.com/XiaTiaoQAQ/drs-last-shadow-bounds/blob/114d06744078f5dd57fe96994fafff6b3cf1c53a/paper/constant-complete.tex#L1-L9) and [Keyu Chen, version 3.0.0, Theorem 1.1](https://github.com/ky-chen23/drs-conjecture-5-1/blob/1538bf35a2ef9d5bb8a22123319a4a99d0e5580f/proof/01_main_theorem_and_proof.md#L29-L42) report the relaxed bound with denominator $4\gamma[1+(N-1)\lambda]$. At unit relaxation these statements also use the fixed-point distance. They do not supply the two-curvature correction for arbitrary ADMM starting pairs.
- [Nguyen, Suh, Jiang and Ma, p. 6](https://arxiv.org/pdf/2506.23475v2#page=6) analyze a saddle-point gap. The [December residual estimates](https://doi.org/10.5281/zenodo.25459947) measure the change in the splitting state. Neither quantity is the dual objective error at the final ADMM multiplier.

## Search record

**Initial search, 23 December 2026.** We checked the article and preprint versions, screened titles of 19 [OpenAlex](https://api.openalex.org/works?filter=cites:W4390232798&select=title,doi,id,publication_year&per_page=150) and 18 [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/s10107-023-02037-0?fields=citations.title,citations.year,citations.externalIds) citing entries, and examined the closest matches. The lists overlap. Web, arXiv and alphaXiv searches included the paper title, `ADMM Zamani conjecture dual objective worst-case sharp bound` and `Douglas Rachford splitting last iterate objective two smooth functions`. GitHub code and issue queries included `"2206.09865" ADMM`, `"s10107-023-02037-0"`, `"ADMM" "Zamani" "dual objective"` and `"ADMM" "Abbaszadehpeivasti" "conjecture"`.

**Renewed search, 23 December 2026.** We revisited the primary statements, citation lists and GitHub queries. We also searched GitHub repositories, web and arXiv for variants including `ADMM de Klerk sharp dual`, `ADMM dual objective language:Lean`, `last multiplier`, `relative curvatures`, `4Nt`, `parallel sum` and `Douglas-Rachford last shadow objective`. [Zenodo](https://zenodo.org/search?q=ADMM%20AND%20%22dual%20objective%22) searches covered both identifiers, the authors, ADMM with `dual objective`, `dual value` or `last-iterate`, and Douglas–Rachford with `two smooth` or `last-iterate`. We compared the statements of the related reports without independently verifying their proofs.

**Access limits.** Both rounds included [X](https://x.com/search?q=ADMM%20Zamani%20dual%20objective%20conjecture&src=typed_query&f=live) and indexed X and Twitter pages. Queries combined ADMM with Zamani, Abbaszadehpeivasti, `2206.09865`, `dual objective` and `last-iterate`. The renewed search also covered Douglas–Rachford objective bounds. Direct X requests returned a JavaScript shell. Indexed searches yielded no relevant announcement. Public indexes can miss recent, private or unindexed work.
