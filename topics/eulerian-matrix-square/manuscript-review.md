# Independent manuscript reading, 22 December 2026

A fresh agent-assisted reader examined `paper.tex` and `eventual.tex` together with cited papers, independently of earlier reviews, code and formal proofs.

Both papers use the shifted descent convention of [Mao and Wang, §4, pp. 10–11](https://arxiv.org/pdf/2607.01572v1#page=10). The fixed-disk and annular results, winding counts and reciprocal approximations cover overlapping ranges for sufficiently large rows. The mixed derivative has the sign needed to separate a close pair of zeros. The threshold remains unspecified.

In §8 of `paper.tex`, Theorem 4 ranks all complex zeros by modulus. I recomputed both small-radius bounds at row 256 and the reciprocal bound at row 40 by rational substitution. All three are below $1/32$. The sign brackets locate two real roots at each end and the circle counts exclude any intervening complex root there. The finite comparisons end at lower rows 255 and 39, respectively, so neither chain misses a pair. This gives the stated extreme ranks in every row from three, with no all-rank conclusion. I did not rerun the finite certificates.

[Xie v2, Theorem 1.7, p. 4](https://aixiv.online/pdf/2612.03519v2#page=4) concerns $xH_n(x)$. Lemma 8.1(2), p. 17 requires a plateau midpoint in the cited window. [Kapre, Proposition 2, p. 3](https://sarveshkapre.com/papers/eulerian-matrix-square/eulerian-matrix-square-v1.0.0.pdf#page=3) rules it out at 352. Theorem 1 on p. 1 reports strict interlacing through upper row 1024 after division by $x$. Both manuscripts correctly separate that objection from the root property. This source comparison does not settle Xie’s all-row argument.

I recommended stating $P_0=1$ separately and restricting $P_n=xH_n$ to positive rows, pointing to §§4–6 for the reciprocal coefficients, and specifying the continued logarithm in the saddle proof where complex $u$ may cross a principal branch cut. Define the plateau by the fixed sum of the maximizing pair as in Kapre §3. The [11 December date](https://aixiv.online/abs/2612.03519v2) is the posting date. Xie’s PDF prints 1 December.

## Editorial follow-up, 22 December 2026

The revision treats row zero separately, locates the reciprocal estimates and specifies the continuous logarithm. Both papers explain the maximizing interval and distinguish the posting and PDF dates. The outside proof remains pending independent verification.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
