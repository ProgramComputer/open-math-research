# Independent manuscript reading, 22 December 2026

A fresh agent-assisted reader examined `paper.tex` and its mathematical sources independently of prior reviews, code and formal proofs.

The statistic and range match [Alexandersson’s original question](https://github.com/PerAlexandersson/symmetricfunctions.com/blob/b4a005205cfd78dd987facedf2e1916ef1e308fd/tex-source/realRootedOpenProblems.tex#L40-L96). [Zuo’s release](https://github.com/AlexZander-666/cycle-minimum-descent-real-roots/releases/tag/v1.0.0), Theorems 1 and 2, covers all cutoffs and their nonnegative mixtures. The manuscript correctly explains why those weights depend only on the minimum cycle length. Its own theorem permits arbitrary type weights in the stated logarithmic range. The distinction and the exceptional single cycle at size five agree with the [current catalog](https://www.symmetricfunctions.com/realRootedWords.htm#longCycleDescentsRealRooted).

The normalization, conjugate-pair sign estimate, use of the two vanishing coefficients to start the induction, and uniform circle bound fit together. The single-cycle comparison starts at 80. The stated exact test ends at 79 and handles sizes one and five separately. I found no gap in that coverage or the deduction from the sign checks. I did not replay the certificates.

For readers new to necklaces, define a primitive necklace as a rotation class of words of least period equal to their length, and identify $\mu$ as the Möbius function. A short normalization note would help with [Gessel and Zhuang, Theorem 3.1(c), p. 15](https://arxiv.org/pdf/2001.00654v2#page=15). Their numerator weights each permutation by one extra power of $t$, so divide by $t$ to recover the formula in §1.

## Editorial follow-up, 22 December 2026

The revision defines the Möbius function notation and primitive necklaces, and explains the shift by one in the numerator. It separates the repository’s type weights from Zuo’s result for cutoff weights.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.

Some publisher redirects or access restrictions prevented a clean automated HTTP pass. The affected references were checked separately by identifier. A publisher may still restrict access to the full text.

- https://doi.org/10.1090/memo/0413
- https://doi.org/10.1090/tran/8539
