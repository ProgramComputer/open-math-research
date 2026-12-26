# Sources and search record for the two-stage comparison

Selection and renewed review on 25 December 2026, US Central time. [Investigation and decision record](https://github.com/ProgramComputer/open-math-research/issues/704).

## What Ketcheson stated

David I. Ketcheson, *High Order Strong Stability Preserving Time Integrators and Numerical Wave Propagation Methods for Hyperbolic PDEs*, University of Washington PhD dissertation, 2009, [§4.5.3, Conjecture 4.5.2, printed p. 48](https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf#page=70). With $p=2n+1$ from the preceding conjecture and $k_0$ a stabilizing history, the displayed assertion is

$$
R_{2,k_0,2n+1}=\max_{k\ge 1} C^I_{1,k,p-1}.
$$

The [author’s wiki, 19 May 2012](https://mathwiki.kaust.edu.sa/david/More%20absolute%20monotonicity%20conjectures?revision=60b31fb40700086d4f7225810447091afa9e3bb4) also states $C^I_{1,k,p-1}=R_{2,k,p}$ for odd $p$ and every $k$ from the first optimizing history on. I checked all six [revisions](https://mathwiki.kaust.edu.sa/_history/david/More%20absolute%20monotonicity%20conjectures). All use $p-1$. The implicit problem in the cited framework has positive order. The literal comparison thus starts at $p=3$. The wiki’s separate square formula for the least history and its all-stage assertion about unused steps are outside this target.

* $R_{2,k,p}$ is the supremum of common absolute monotonicity radii of $k$ real polynomials $\psi_i$ of degree at most two satisfying $\sum_{i=1}^k e^{-iz}\psi_i(z)=1+O(z^{p+1})$. Here $i$ is a lag. Test every derivative from order zero up on $(-r,0]$. See [thesis (2.17)](https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf#page=35), [§3.2](https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf#page=45), [Definition 4.2.1 and LP 1](https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf#page=62).
* $C^I_{1,k,d}$ is the best SSP coefficient for a fixed-step implicit linear multistep method of order at least $d$ without downwinding. Use [§5.3, pp. 55–56](https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf#page=77) and [Németh and Ketcheson v2, (7) and (9), pp. 3–4](https://arxiv.org/pdf/1504.03930v2#page=3). With lags measured backwards, $\beta_0\ge 0$ multiplies the new derivative. Require $\alpha_i\ge r\beta_i\ge 0$ at $1\le i\le k$ and $\sum_i(\alpha_i f(i)-\beta_i f'(i))=f(0)+\beta_0 f'(0)$ for every polynomial through degree $d$, including constants. The ratio in (5.3) applies to previous values. The range in the following (5.4) would include the new derivative, where there is no previous-value coefficient. I use (5.2)–(5.3) and the later explicit definition of the implicit LP above. See the [author's errata, items 1 and 11](https://github.com/ketch/quarto-site/blob/46dda6148907188784015c68ed546adb857141c4/papers/2009_monotonicity-glms/index.qmd) on consistency and the new derivative.

Ketcheson’s [journal paper](https://doi.org/10.1090/S0025-5718-09-02209-1), Math. Comp. 78 (2009), 1497–1513, gives the framework and data, with no numbered conjecture 4.5.2. Its [Table 2, p. 1505](https://www.davidketcheson.info/assets/papers/2009_monotonicity-glms.pdf#page=9) and [Table 5, p. 1510](https://www.davidketcheson.info/assets/papers/2009_monotonicity-glms.pdf#page=14) give the following rounded values.

| $(p,k)$ | Explicit two-stage $p$ | Implicit $p-1$ | Implicit $p+1$ |
|---|---|---|---|
| $(3,4)$ | 1.243 | 2.000 | 1.243 |
| $(5,9)$ | 0.905 | 1.243 | 0.905 |

These finite tables suggest a different index. They cannot settle the global extrema. The order correction in our theorem is our proposal.

## What changes if we succeed?

Let $A_p=\sup_k R_{2,k,p}$ and $B_d=\sup_k C^I_{1,k,d}$. The [paper](paper.pdf) proves the following for every odd $p\ge3$.

$$
A_p=B_{p+1}<B_{p-1}.
$$

The strict inequality addresses the question in the thesis. The equality gives a construction and upper certificate in every order, changing the search for an optimal two-stage explicit scheme to a single implicit multistep optimization. It also tells designers which upper bound applies to two-stage nonlinear schemes. [Bresten et al., §3, p. 754, and §4.2.2, p. 758](https://www.davidketcheson.info/assets/papers/2017_msrk.pdf#page=8) use these linear thresholds to bound nonlinear multistep Runge–Kutta methods and report a four-step optimum in the two-stage third-order search. [Constantinescu and Sandu, §8, p. 3148](https://web.cels.anl.gov/~emconsta/Repository/Papers/Constantinescu_A2010b.pdf#page=19) study storage versus allowable step size. A method designer currently comparing LP 1 for increasing histories could stop at zero gap between an explicit feasible tuple and the transferred global upper bound. Test in units of the forward Euler step, recording actual nonzero lag count and largest lag. This says nothing by itself about observed runtime, nonlinear order or internal-stage stability.

[The companion result, #685](https://github.com/ProgramComputer/open-math-research/issues/685) proves that $A_p$ is attained at a finite history. It explicitly leaves 4.5.2 separate. Ketcheson’s bound gives $A_p\le2$. [Adrián Németh and David I. Ketcheson, v2, 6 April 2016](https://arxiv.org/abs/1504.03930v2), [Theorem 4.1 and Proposition 4.2, p. 16](https://arxiv.org/pdf/1504.03930v2#page=16), give $C^I_{1,k,d}\le \max(0,(2k-d)/(k-1))$ for $k\ge2,d\ge2$, and attainment for positive coefficients. [Theorems 6.2 and 6.4, pp. 21–22](https://arxiv.org/pdf/1504.03930v2#page=21) give finite stabilization, uniqueness and zero positive-lag slack for even implicit order. Their odd-order gap of at least $1/(k-1)$ from $B_{p-1}$ at sufficiently large finite $k$, together with attainment at order $p+1$ and order nesting, already implies $B_{p+1}<B_{p-1}$. These results do not give the exact cross-class comparison. The two implicit results refer back to proofs of the explicit versions. The proof here does not rely on those adaptations.

## Search and limitations

Checked both branch READMEs, all 36 returned repository issues with the GitHub CLI, and body searches for 4.5.2 and Ketcheson with implicit. Only #685 discussed the adjacent question. Web and alphaXiv searches covered SSP Runge–Kutta barriers and current preprints. [Yu, Zhu and Weng](https://arxiv.org/abs/2610.37425) report the implicit RK coefficients for orders two and three. [Gottlieb et al.](https://arxiv.org/abs/2611.07981) report a sharp second-order implicit RK bound. [Jensen, Ketcheson and Lóczi](https://arxiv.org/abs/2610.22685) optimize stiff second-order error constants. [Takacs](https://arxiv.org/abs/2607.08694) studies nonstandard multistage multistep methods. These abstract checks concern different objectives or method classes.

I checked OpenAlex citing-title lists for [the 2009 paper](https://api.openalex.org/works?filter=cites:W2065376751&select=title,doi,publication_year&per_page=200) (43), [the 2016 preprint](https://api.openalex.org/works?filter=cites:W2202201296&select=title,doi,publication_year&per_page=200) (4) and [Bresten et al.](https://api.openalex.org/works?filter=cites:W2189516201&select=title,doi,publication_year&per_page=200) (45), with overlap. Only selected papers were read. Search terms included the following.

- Web, arXiv and Hexagon searches included `"Ketcheson" "4.5.2" threshold factors "implicit" p+1 absolute monotonicity`, `"threshold factors" "two-stage" "multistep" Ketcheson implicit equality 2026 explicit GLM p+1`, `"implicit multistep" "two-stage explicit" SSP threshold factor`, `"linear multistep methods" "exponential distribution" quadrature threshold optimal implicit SSP`, `"R_{2,k,3}" optimal threshold factor`, `"1.2426" "Lenferink" SSP`, and contractivity preservation, odd order, general linear methods and Németh.
- Zenodo searches for `"threshold factors" AND "two-stage"`, `"threshold factor" AND "multistep" AND "Ketcheson"`, `"monotonicity" AND "Ketcheson" AND "4.5.2"`, and `"general linear methods" AND "threshold factors" AND "SSP"` each returned zero.
- GitHub [code](https://github.com/search?q=%22Ketcheson%22+%22Conjecture+4.5.2%22&type=code) and [issues](https://github.com/search?q=%22Ketcheson%22+%22Conjecture+4.5.2%22&type=issues) via CLI used `"Ketcheson" "Conjecture 4.5.2"`, `"Ketcheson" "R_{2,k,p}"`, `"Ketcheson" "two-stage" "threshold factors"`, `"More absolute monotonicity conjectures"`, `"Ketcheson" "implicit" "threshold factors" "odd"`, and `"implicit" "SSP" "Ketcheson" "Németh" "duality"`. Only the [repository's earlier screen](https://github.com/ProgramComputer/open-math-research/blob/90aa6fcae9f0221cfe1a69aeecefb8cbf246ca61/topics/odd-threshold/literature.md) surfaced.
- Indexed X queries used `site:x.com Ketcheson "4.5.2" SSP`, `site:twitter.com "Ketcheson" "4.5.2"`, `site:x.com Ketcheson "threshold factors" "implicit" multistep`, `site:x.com "two-stage" "absolute monotonicity" Ketcheson SSP`, and `site:x.com "linear multistep" "Ketcheson" coefficient threshold implicit general linear`. No relevant indexed result appeared. Direct Chrome [X](https://x.com/search?q=Ketcheson%20%224.5.2%22&f=live) Latest searches on 25 December for `Ketcheson "4.5.2"`, `"threshold factors" "implicit" Ketcheson` and `"two-stage" "absolute monotonicity" Ketcheson` each displayed no results. These searches do not cover unindexed or private material.

## Recheck after the argument

The [independent source check](independent.md) and [blind review](blind-review.md) compared the claims with the dissertation and wiki. [Németh and Ketcheson, Theorem 4.2](https://arxiv.org/pdf/1504.03930v2#page=17) compares one-stage classes. Their even-order implicit stabilization and uniqueness results overlap the implicit part. They do not supply the two-stage transfer. The [companion stabilization theorem](../odd-threshold/README.md) covers any stage count and has no such transfer either.

The following searches were repeated or expanded after the proof on 25 December 2026.

- Web queries combined `Ketcheson`, `4.5.2`, `absolute monotonicity`, `threshold factors`, `Németh`, `quadrature`, `optimal order`, `p+1`, `two stage` and `implicit multistep`. I checked the [author’s journal page and corrections](https://www.davidketcheson.info/papers/2009_monotonicity-glms/), the dated wiki and the arXiv revision. Results on implicit Runge–Kutta stages and order barriers did not address these two objectives.
- GitHub code and issue queries were `"Ketcheson" "Conjecture 4.5.2"`, `"R_{2,k,p}" "Ketcheson"`, `"absolute monotonicity" "two-stage" "implicit" "Ketcheson"`, `"optimal threshold" "multistep" "quadrature"`, `"two-stage" "threshold factors" "implicit"` and `"Ketcheson" "two-stage" "p+1" "threshold"`. Only this investigation's issue appeared.
- Direct [X Latest](https://x.com/search?q=Ketcheson%20%28%224.5.2%22%20OR%20%22threshold%20factors%22%20OR%20%22implicit%20multistep%22%29&f=live) searches in Chrome for `Ketcheson ("4.5.2" OR "threshold factors" OR "implicit multistep")` and `("absolute monotonicity" OR "threshold factors") ("two-stage" OR "multistep")` each displayed no results.

No prior proof of the cross-class identity or all-order disproof appeared in the sources examined. The rounded values predate this work. A differently indexed statement or unpublished correction could still exist. No priority claim follows from an empty search.
