# Uniform-square comparison and prior work

Agent-assisted source screen, 29 December 2026 UTC. The model is the single receiver in Vasconcelos and Mitra, [§II, (4)–(8), p. 234](https://mullervasconcelos.github.io/Resources/ODSS.pdf#page=3). Here the input is uniform on $[-b,b]^2$, $b>0$. A measurable scheduler seeing both values chooses one index. The receiver gets the index and the exact value at that index. It estimates both readings under the sum of squared errors. The sharp result is an infimum of $b^2/12$, attained only by the two complementary sign conventions up to null sets. This is a supporting problem. The source's explicit [conjecture in Remark 3](https://mullervasconcelos.github.io/Resources/ODSS.pdf#page=4) concerns Gaussians.

## Direct precedent for the scheduler

Credit **Vinay Praneeth Boda and Prakash Narayan** for the discrete parity sampler. Their [Sampling Rate Distortion](https://doi.org/10.1109/TIT.2016.2633256), IEEE Transactions on Information Theory **63** (1), 563–574, appeared online on 1 December 2016, January 2017 issue. [Example 2(i), p. 567, equation (24)](https://user.eng.umd.edu/~prakash/papers/Boda_Narayan_IT_2017.pdf#page=5) takes the first coordinate for equal bits and the second for different bits. [Example 2(ii), p. 568](https://user.eng.umd.edu/~prakash/papers/Boda_Narayan_IT_2017.pdf#page=6) notes that the chosen index and its bit determine both bits. The [14 July 2016 preprint, Example 2, equation (24), PDF p. 9](https://arxiv.org/pdf/1607.04143v1#page=9) already contains the sampler. The article mentions conference precursors from 2014, 2015 and 2016. I did not establish which first contained this example.

Apply the binary sampler to the two sign bits. The revealed value gives its own sign, so the receiver knows the hidden sign from the index. For independent uniform readings on the square, the conditional hidden magnitude is uniform on $[0,b]$ and its midpoint minimizes squared error. This gives the achievable value above directly from a known code. Boda and Narayan work with a discrete memoryless multiple source, compression and probability of error in their example. They do not give a converse for all measurable choices of an exact real coordinate, characterize the continuous equality case or use a small square to improve the Gaussian scheduler.

## What the continuous converse adds

For a fixed candidate estimation rule, consider the set where the hidden-coordinate absolute error is at most $t$. At each observed value, the allowed hidden values occupy length at most $2t$. Counting both choices of index gives total area at most $2(2b)(2t)$ and probability at most $\min(1,2t/b)$. The sign policy with midpoint estimation attains this for all $t\ge0$. This argument compares the error distributions of arbitrary joint policies. Standard scalar quantization of one prespecified variable would miss the scheduler's freedom to choose either reading. The equality question adds a geometric constraint. The two families of intervals from the different packet indices must give a common partition of the square.

Classical ingredients worth distinguishing from this joint result include the following.

- [Lieb and Loss, Analysis, 2nd ed. (2001)](https://doi.org/10.1090/gsm/014), [Theorem 1.14, p. 28](https://www.math.toronto.edu/almut/MAT1000/LL-1.pdf#page=28), gives the bathtub principle. With Lebesgue measure, a fixed center $c$, integrand $(u-c)^2$ and positive finite prescribed mass $\ell$, the sublevel sets have finite measure and the level sets have measure zero. Thus a centered interval minimizes the integral and has cost $\ell^3/12$. This is a one-dimensional ingredient of the slicing proof.
- [Wolfgang Kreitmeier, Kybernetika **46** (2010), 96–113, Theorem 3.1, p. 101](https://www.kybernetika.cz/content/2010/1/96/paper.pdf#page=6) surveys the scalar uniform case, crediting the fixed-size result to Graf and Luschgy, Example 5.5. The familiar two-cell midpoint quantizer on $[-b,b]$ has distortion $b^2/12$. Its codebook has two points. In the scheduling problem the estimate of the hidden coordinate may use the entire real reading as well as the index.

## Other comparisons

- [Vasconcelos and Mitra, Data-Driven Sensor Scheduling for Remote Estimation in Wireless Networks](https://doi.org/10.1109/TCNS.2021.3050136), IEEE TCNS **8** (2), 725–737, June 2021. The [published broadcast model, §IV, Remark 3 and Definition 2, (45), p. 730](https://mullervasconcelos.github.io/Resources/Data-Driven_Sensor_Scheduling_for_Remote_Estimation_in_Wireless_Networks.pdf#page=6) constrains each off-index estimate to a single affine function of the transmitted value for each ordered pair of indices. The sign-dependent midpoint cannot be such an affine function. Their unicast model gives an erasure to the other estimator.
- [Vinay Praneeth Boda, Reconstructing Gaussian Sources by Spatial Sampling](https://doi.org/10.1109/TIT.2019.2903152), 2019, [preprint Definition 1, p. 3](https://arxiv.org/pdf/1803.05605#page=3), samples a fixed subset, without observation-dependent index selection.
- [Sagnik Bhattacharya and Prakash Narayan, Universal Single-Shot Sampling Rate Distortion](https://doi.org/10.1109/ISIT45174.2021.9518150), 2021, [p. 1](https://sagnikb.github.io/assets/pdfs/sb-pn-isit-2021.pdf#page=1), apply an additional encoder to the sampled outputs and subset. The receiver sees only the encoder's output, under an excess-distortion criterion.
- [Emrah Akyol, Kenneth Rose and Tor Ramstad, Optimized Analog Mappings for Distributed Source-Channel Coding](https://doi.org/10.1109/DCC.2010.92), DCC 2010, 159–168, [p. 159](https://scl.ece.ucsb.edu/sites/default/files/publications/d10_6_0.pdf#page=1), optimize power-constrained transformations between signal and channel spaces. There is no requirement to reveal one coordinate exactly together with its index.
- [Vasconcelos and Câmara, Strategic information disclosure with communication constraints and private preferences](https://arxiv.org/pdf/2410.00322v1#page=1), 1 October 2024, introduces preferences and a message from the receiver. The equilibrium question differs from a joint mean-square-error minimum.

## The Gaussian validation table

I rendered the first and sixth pages of [arXiv:2405.10892v1](https://arxiv.org/pdf/2405.10892v1#page=6), submitted 17 May 2024. The authors are **Marcos M. Vasconcelos and Yifei Zhang**. The title is [Neuroscheduling for Remote Estimation](https://doi.org/10.1109/IEEECONF60004.2024.10943108). [Crossref](https://api.crossref.org/works/10.1109/IEEECONF60004.2024.10943108) records the 2024 58th Asilomar Conference on Signals, Systems, and Computers, Pacific Grove, 27–30 October 2024, pp. 1762–1767. Its publication date field is 27 October 2024. The DOI was registered 4 April 2025.

Table I on p. 6 of the preprint has the caption “Validation cost of four different estimators for the symmetric Gaussian with different correlation values.” At zero correlation the MMSE and Linear columns both read 0.363, the SoftPlus column 0.303 and the Polynomial column 0.334. I verified these values visually against that preprint. Cite the preprint for the table, as I did not inspect the IEEE proceedings PDF. This provides earlier empirical evidence in the Gaussian case. The table does not address a continuous uniform source.

## Search details and limits

I searched the public web, arXiv and OpenAlex on 29 December 2026 UTC. I inspected [the 13 titles returned by OpenAlex for work citing Sampling Rate Distortion](https://api.openalex.org/works?filter=cites:W2067566820&per_page=100&select=title,doi). The 2014 conference and 2017 journal DOIs map to the same OpenAlex work identifier, limiting the precision of that search. For the original article and Neuroscheduling see the separate Gaussian screening note. Representative additional queries follow.

~~~text
"observation-driven scheduling" "uniform distribution" two sensors decoder max optimality
"uniform sources" sensor scheduling estimator optimal packet index
"hard information" optimal disclosure uniform two sources squared error
"sampling rate distortion" continuous sources informed decoder k-MRS Gaussian
"memoryless sampling" sampling rate distortion binary sampler Boda independent
"uniform square" squared error optimal reconstruction coordinate distortion
"zero delay" analog source coding mappings Shannon Kotelnikov 2:1
"uniform distribution" optimal quantization optimal set n-means
"coordinate selection" nonlinear analog data compression side information
~~~

The following GitHub searches returned no matching issues or code. A repository search for sampling-rate-distortion returned 11 hits, mostly audio processing, without a relevant title or description.

~~~text
issues: "sampling rate distortion" Boda "uniform"
issues: "uniform" "observation-driven scheduling" estimation
code: "Boda" "uniform" "memoryless sampling rate distortion"
code: "Vasconcelos" "max-scheduler" Gaussian uniform
~~~

The coordinating researcher handled the direct X check for the main conjecture. I did not conduct a separate direct X session. I found no proof of the sharp continuous scheduling bound or its equality characterization in the inspected material. Coverage of conference papers, theses, non-indexed material and later versions is incomplete. The parity construction is prior work, and no priority assertion follows from this screen.
