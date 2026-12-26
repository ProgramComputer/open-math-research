# Prior work on online peak reduction with charging losses

The [initial search for issue #729](https://github.com/ProgramComputer/open-math-research/issues/729) and a second search after the proposed proof found no earlier resolution for either lossy threshold rule in the sources checked.

## Source and scope

Matthew P. Johnson, Amotz Bar-Noy, Ou Liu and Yi Feng, [Energy peak shaving with local storage](https://doi.org/10.1016/j.suscom.2011.05.001), *Sustainable Computing: Informatics and Systems* **1**(3), 177–188 (September 2011). The [journal abstract and section excerpts](https://www.sciencedirect.com/science/article/abs/pii/S2210537911000357) state the conjecture and identify Algorithms 2.a and 2.b. Given the horizon and the positive maximum effective demand, each rule should save at least $1/H_n$ of the offline peak reduction over $n$ slots, where $H_n$ is the harmonic number.

Section and page numbers below refer to the **2 July 2011 preprint** (CiteSeerX `9c2f0659f1fec5ff815c4e76bd849b3aa48b65e9`). We checked indexed text. The direct download failed and access to the journal was limited to excerpts.

- Section 2 (p. 6) allows negative effective demands. Table 3 and Definitions 6.1–6.2 (p. 19) use a fixed positive charging efficiency. Rule 2.a considers every subinterval seen so far. Rule 2.b uses the interval from the latest full start.
- Theorem 7.3 and Corollary 7.4 (pp. 24–25) depend on the nonconvex program LP2. Figure 4 sets the initial charge equal to capacity and credits only converted energy. The tests cover selected horizons up to 100. Section 9 (pp. 29–30) asks for an analytic proof.

The theorem here caps **retained energy** and includes the current slot when finding the latest full start. The underflow correction would raise a request to cover a shortfall. These conventions follow the balance in Figure 4, Definition 6.2 and the prose on p. 18. The generic pseudocode on p. 17 caps gross input and reverses the shortfall test. That literal reading falls outside the theorem. The proof covers signed and nonnegative requests separately and permits a different efficiency revealed with each demand. There is no terminal charge requirement, power limit or loss over time.

## Earlier and related results

- Bar-Noy, Johnson and Liu’s [2007 report](https://academicworks.cuny.edu/gc_cs_tr/298/) treats losses offline. In the 15 October 2007 draft, Table 2 is lossless and §5 leaves the online adaptation open. Their [WAOA 2008 paper](https://doi.org/10.1007/978-3-540-93980-1_12), published in 2009, gives the [lossless analysis, §§4.1–4.2](https://people.cs.pitt.edu/~kirk/cs3150spring2010/waoa08.pdf#page=8).
- Bar-Noy, Feng, Johnson and Liu already gave the lossy rules at [WEA 2008](https://doi.org/10.1007/978-3-540-68552-4_15), pp. 194–207. See the [author PDF, p. 4](https://people.cs.pitt.edu/~kirk/cs3150spring2010/BarNoy1.pdf#page=4) and [Theorem 5 and Corollary 3, pp. 9–10](https://people.cs.pitt.edu/~kirk/cs3150spring2010/BarNoy1.pdf#page=9). Both results depend on LP2.
- Mo, Lin, Chen and Qin optimize [peak reduction](https://doi.org/10.1145/3447555.3464857) with a fixed discharge inventory and [leave recharging for future work](https://arxiv.org/pdf/2105.04728v1#page=10). Their [February 2026 article](https://doi.org/10.1016/j.automatica.2025.112687) minimizes peak purchases. [Their preprint, §6.4](https://arxiv.org/pdf/2103.00005v3#page=15) explains the difficulty of replenishment. [Feng et al., Theorem 4](https://doi.org/10.1049/dgt2.12012) analyze a randomized policy with predictions of peak time.

## Search record

**Initial and renewed searches, 26 December 2026.** We screened OpenAlex citation titles for the [journal](https://api.openalex.org/works?filter=cites:W2150220020&per_page=200&select=id,doi,title) (62), [WEA](https://api.openalex.org/works?filter=cites:W147998426&per_page=200&select=id,doi,title) (26) and [WAOA](https://api.openalex.org/works?filter=cites:W1604683485&per_page=200&select=id,doi,title) (40), plus [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1016/j.suscom.2011.05.001?fields=citations.title,externalIds) (62). The lists overlap. We examined the closest matches.

Web, arXiv and GitHub searches covered the titles, DOI, authors and combinations of `peak shaving`, `lossy batteries`, `competitive ratio`, `harmonic` and `factor-revealing`. The renewed search included `generalized average`, `peak-demand reduction maximization`, `recharging` and `replenishment`. GitHub checks covered code, Lean files, issues and repository READMEs. Initial Zenodo requests timed out. Renewed [Zenodo searches](https://zenodo.org/search?q=%22peak%20shaving%22%20AND%20%22competitive%20ratio%22) returned no matches for the titles, DOI fragment or targeted term pairs.

The lead researcher checked [X Latest](https://x.com/search?q=%22Energy%20peak%20shaving%20with%20local%20storage%22%20OR%20%22suscom.2011.05.001%22&f=live) directly on 26 December UTC. Both rounds returned no results for `"Energy peak shaving with local storage" OR "suscom.2011.05.001"`. The following queries also returned no results.

- Initial — `"peak shaving" ("Bar-Noy" OR "lossy batteries" OR "competitive ratio")` and `"When to Reap and When to Sow" "batteries"`.
- Renewed — `"peak shaving" ("Bar-Noy" OR "harmonic competitiveness" OR "lossy batteries")` and `"peak reduction" "competitive" ("recharging" OR "lossy storage")`.

We sampled broad search results. Public indexes can miss recent, private or unindexed work.
