# Independent manuscript review of interlacing through the first quintic

Agent-assisted reader review, December 22, 2026. I read the manuscript independently of the formal sources and earlier verdicts.

**Verdict.** Theorem 1 proves the stated part of Alexandersson’s conjecture. Reversing the order of negative roots to list their moduli gives exactly the [SymCat convention](https://github.com/PerAlexandersson/symmetricfunctions.com/blob/b4a005205cfd78dd987facedf2e1916ef1e308fd/tex-source/realRootedInterlacing.tex#L33-L49). The last new row has size $5j$. Its successor lies outside this result. The context agrees with [Abdelli v1.1.0](https://doi.org/10.5281/zenodo.24835198), Theorems 2.7, 3.5 and 4.7.

I checked the common coordinate, errors for negative coefficient indices, scaled differences, reciprocal estimate at the last root, Bézout sign and both low-degree transitions. With Python 3.13.5 I replayed all seven checks from the cited revision. The 1,688 rectangles and 10,142 finite pairs match the paper. The two finite methods returned the same coefficient digests in each degree.

**Readability and correction.** The proof plan explains why subtracting consecutive rows makes a uniform check possible. In Section 3.2 replace “all-size strict growth” with the exact range. For minimum marked size $d$ the moment of order $k$ is zero for $n<kd$ and increases strictly from $n$ to $n+1$ for $n\ge kd-1$. The proof already gives this range, which suffices throughout.

## Editorial follow-up, 22 December 2026

The text now specifies the first step of strict growth. Earlier moments are zero. The correction leaves the interlacing theorem unchanged.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
