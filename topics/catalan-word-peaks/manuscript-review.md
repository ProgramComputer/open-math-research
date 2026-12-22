# Independent manuscript reading, 22 December 2026

A fresh agent-assisted reader examined `catalan-strict-peaks.tex` and its mathematical sources independently of prior reviews, code and formal proofs.

The word condition, peak statistic and shifted coefficients agree with [Alexandersson’s original statement](https://github.com/PerAlexandersson/symmetricfunctions.com/blob/b4a005205cfd78dd987facedf2e1916ef1e308fd/tex-source/realRootedOpenProblems.tex#L315-L340). The cited [Baril et al. article](https://doi.org/10.26493/2590-9770.1794.fc5), Theorem 5.1 and its specialization on pp. 17–18, uses nonempty words and short peaks. Adding the empty word gives the stated quadratic. The paper credits the [earlier eventual argument](https://github.com/1337isnot1337/solved-conjectures/blob/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/alexandersson-catalan-peaks/EVENTUAL-ZEROS.md) and distinguishes the [remaining question about proof methods](https://www.symmetricfunctions.com/realRootedCatalan.htm#catalanWordPeaksRealRooted).

The checkpoints exhaust the degree. The covariance estimate supplies signs at middle roots and the two endpoint arguments give the required orientation for both parities. Rational substitution confirmed the local and covariance bounds at 150 and the two tail checks at 150–153. The finite argument explains why the sign tests suffice and how row 150 joins the ranges. I found no missing case in this proof structure. I did not replay the row certificates.

Two clarifications would help. Restrict the moment formula in §4 to integer orders $1\le j<n-1/2$ since higher moments diverge. Only orders through four enter the estimates. In §5 emphasize that the chord changes the continuation to $x=c$, explaining why a pole contributes there although the radial construction in §2 had a removable singularity.

## Editorial follow-up, 22 December 2026

The moment formula now states the integrability restriction. The contour argument explains how the continuation changes the sign of the square root at the apparent pole. The catalog link distinguishes the theorem from the question about a different proof.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
