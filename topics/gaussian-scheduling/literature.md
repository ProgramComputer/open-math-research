# Scope and prior work on Gaussian sensor scheduling

## The original conjecture

Marcos M. Vasconcelos and Urbashi Mitra, [Observation-Driven Scheduling for Remote Estimation of Two Gaussian Random Variables](https://doi.org/10.1109/TCNS.2019.2900864), IEEE Transactions on Control of Network Systems **7** (1), 232–244. The [first page](https://mullervasconcelos.github.io/Resources/ODSS.pdf#page=1) gives 21 February 2019 as the online publication date and 18 March 2020 as the date of the journal version.

- [Section II, p. 234, Problem 1 and (4)–(10)](https://mullervasconcelos.github.io/Resources/ODSS.pdf#page=3). A measurable scheduler observes two centered jointly Gaussian readings with positive variances and correlation $\rho\in[0,1)$. It chooses an index. One receiver sees both that index and the corresponding reading. It estimates both coordinates to minimize the expected sum of squared errors. In particular, the receiver may exploit the information conveyed by the choice of index.
- [Section III, pp. 234–235, Definitions 1–3 and Remark 3](https://mullervasconcelos.github.io/Resources/ODSS.pdf#page=4). Max scheduling sends the larger absolute value, choosing the first coordinate at ties. The proposed estimator reproduces the reading and sets the other estimate to zero under independence, or uses the soft estimator in (13)–(14) for equal variances. The authors conjecture global optimality in each respective regime. The two regimes overlap for independent equal-variance readings. Theorems 1 and 2 concern changing only one player at a time. A joint improvement is consistent with both.
- [Example 1, p. 240](https://mullervasconcelos.github.io/Resources/ODSS.pdf#page=9) reiterates the conjecture about the soft estimator. The [conclusion, p. 242](https://mullervasconcelos.github.io/Resources/ODSS.pdf#page=11) calls global optimality open and uses the name of the mean estimator for both cases. Remark 3, read with the adjoining theorem statements, identifies the two different estimators precisely.

The same authors' [5 April 2018 preprint, Remark 2, p. 6](https://arxiv.org/pdf/1804.01709v1#page=6) already states the conjecture. Their [ICC 2017 conference paper](https://doi.org/10.1109/ICC.2017.7996567) presented preliminary results according to p. 234 of the journal version. I did not establish that the conference paper already stated the conjecture.

## Prior numerical evidence

Vasconcelos and Yifei Zhang, [Neuroscheduling for Remote Estimation](https://doi.org/10.1109/IEEECONF60004.2024.10943108), Asilomar 2024, pp. 1762–1767, provide important prior evidence. See the [17 May 2024 preprint, §IV and Table I, pp. 5–6](https://arxiv.org/pdf/2405.10892v1#page=6). For the symmetric Gaussian case with zero correlation, they report validation costs of $0.363$ for MMSE, $0.303$ for SoftPlus and $0.334$ for the polynomial method. They also report improvements at positive correlations. The table gives validation results. It does not certify an inequality for the exact distribution. Section V describes the optimal scheduler as unknown. Any contribution here concerns a rigorous population comparison. The empirical advantage of alternative scheduling and estimation policies predates this investigation.

## Related results and distinctions

- Vasconcelos, Mukul Gagrani, Ashutosh Nayyar and Mitra, [Optimal Scheduling Strategy for Networked Estimation With Energy Harvesting](https://doi.org/10.1109/TCNS.2020.2997191), December 2020. In the [16 August 2019 preprint, pp. 5–6](https://arxiv.org/pdf/1908.06070v1#page=5), two separate receivers each see their own reading or an erasure. The receiver missing its reading cannot use the transmitted value. Their global guarantee addresses a different information structure.
- Vasconcelos and Mitra, [Data-Driven Sensor Scheduling for Remote Estimation in Wireless Networks](https://doi.org/10.1109/TCNS.2021.3050136), June 2021. The [5 December 2019 preprint, pp. 1–3](https://arxiv.org/pdf/1912.02411v1#page=1) considers unicast and broadcast networks and seeks local solutions by empirical risk minimization.
- Vasconcelos and Odilon Câmara, [Strategic information disclosure with communication constraints and private preferences](https://doi.org/10.23919/ACC63710.2025.11107868), ACC 2025. In the [1 October 2024 preprint, p. 1](https://arxiv.org/pdf/2410.00322v1#page=1), the receiver has private preferences and sends a message before disclosure. That game concerns different information and optimality conditions.

## Eligibility and decision

A network designer may choose between sending the largest absolute reading and using the packet index to encode information about the missing reading. The appropriate benchmark is the original expected sum of squared errors at exactly one packet per observation pair. A strict decrease refutes global optimality. Finding the optimal joint policy would answer a separate, harder question. No field performance claim follows from a Gaussian model.

The first test is whether a change of both policies on a small square around zero lowers the exact expectation while using only the packet specified in (5). The density on this square is nearly constant, so a rigorous comparison can start with a uniform square and then bound the density variation. Proceed only with a strict inequality for admissible measurable policies. A simulation alone would add little to the 2024 results. The problem merits priority because it tests a conjecture with earlier numerical evidence and can distinguish a mutual best response from a jointly optimal sensor policy using the original objective.

## Status screen, 29 December 2026 UTC

I checked the publication, dated preprints, later work and Crossref bibliographic records. OpenAlex citation queries returned [21 records for the journal article](https://api.openalex.org/works?filter=cites:W2917087093&per_page=100&select=title,doi), [two for the 2017 paper](https://api.openalex.org/works?filter=cites:W2741077605&per_page=100&select=title,doi) and [one for the 2024 paper](https://api.openalex.org/works?filter=cites:W4409156411&per_page=100&select=title,doi). I screened the titles and examined the relevant distinctions above. A separate article-level OpenAlex counter reported 23 citations for the journal paper, so the 21 retrieved titles may be incomplete.

Web and arXiv searches combined Vasconcelos, Mitra, Gaussian sources, observation-driven scheduling, remote estimation, max-scheduler, max scheduling, global optimality, signaling, counterexample, suboptimal, neuroscheduling, MMSE and 2026. I included searches restricted to Hexagon, Zenodo, GitHub and OpenReview, and a search for recent work since December 2025. No prior certified disproof emerged.

GitHub issue searches used the following queries.

~~~text
"observation-driven scheduling" "Gaussian"
"1804.01709" "estimation"
"Neuroscheduling" "Estimation"
"max-scheduler" Vasconcelos
"Vasconcelos" "Mitra" "remote estimation" counterexample
~~~

Repository searches used “observation-driven scheduling Gaussian” and “neuroscheduling estimation”. Code searches used the following queries.

~~~text
"1804.01709" "scheduling"
"Observation-Driven Scheduling" "Gaussian"
"2900864" "Vasconcelos"
"Neuroscheduling for Remote Estimation"
~~~

The final code query returned a bibliographic dataset hit. All other GitHub queries returned empty lists. The coordinating researcher also checked X Latest directly in Chrome on the same UTC date. It displayed “No results” for the query below.

~~~text
("Observation-driven scheduling" OR "max scheduling" OR "1804.01709") (Gaussian OR Vasconcelos OR Mitra) (counterexample OR suboptimal OR globally)
~~~

Public search and citation indexes have gaps. I relied on the dated public preprints for the related technical comparisons and did not inspect every proceedings version or all citing papers in full. This screen establishes no priority claim.

## Second check before publication, 29 December 2026 UTC

The [uniform-square screen](square-screen.md) identifies the earlier binary parity sampler of Boda and Narayan. An alphaXiv search on Vasconcelos, max-scheduling, Neuroscheduling, remote estimation and sampling rate distortion also returned their [2016 preprint](https://arxiv.org/abs/1607.04143) and the [2024 numerical work](https://arxiv.org/abs/2405.10892).

These GitHub queries returned empty lists. The issue searches excluded this repository.

~~~text
issues: "Vasconcelos" "max scheduling" "estimator"
issues: "1804.01709" "optimality"
code: "Vasconcelos" "Gaussian" "max-scheduling"
code: "uniform" "Neuroscheduling" "estimator"
~~~

The following two direct X Latest searches in Chrome both displayed “No results”.

~~~text
("max-scheduling" OR "neuroscheduling" OR "1804.01709" OR "Observation-driven scheduling") ("remote estimation" OR "Mitra" OR "Gaussian" OR "Vasconcelos")
("sampling rate distortion" OR "sensor scheduling") ("uniform square" OR "parity sampler" OR "uniform sources")
~~~

No earlier rigorous resolution of the original Gaussian question was identified in these searches. The explicit sampling idea and empirical evidence are prior work.
