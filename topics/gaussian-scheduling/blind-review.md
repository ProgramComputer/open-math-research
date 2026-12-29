# Blind review of the two-sensor scheduling argument

Agent-assisted mathematical and exposition review. I read the anonymous manuscript and the published sources, reconstructed the calculations, and recorded this judgment before opening the Lean files. I had no authorship information or prior verdict.

## Judgment on the manuscript

**Pass on the exact conjecture.** The proposed joint policy disproves both universal global-optimality assertions in [Vasconcelos and Mitra, IEEE TCNS 7 (2020), Remark 3, p. 235](https://mullervasconcelos.github.io/Resources/ODSS.pdf#page=4), DOI [10.1109/TCNS.2019.2900864](https://doi.org/10.1109/TCNS.2019.2900864). The independent unit-variance pair alone is sufficient. The general density theorem also gives strict improvement for each nonsingular jointly Gaussian case specified there, including positive correlations. The exact optimal Gaussian policy remains undetermined. The argument leaves Theorems 1 and 2 on person-by-person optimality intact.

I found no mathematical gap. One sentence about uniqueness needs a scope clarification, as explained below.

## Check from the packet definition

In [§§II–III, pp. 234–235](https://mullervasconcelos.github.io/Resources/ODSS.pdf#page=3), (4)–(8) permit one measurable choice from two indices, transmission of that index and the unmodified selected reading, and one joint decoder. The risk adds the squared errors without dividing by two. Definitions 1–3 give the max rule with ties going to sensor 1, the zero fill and the soft fill. For correlation zero the numerator in (14) integrates an odd function over a symmetric interval. Thus the soft fill and zero fill agree for nonzero packets and admit the same null-set convention at zero. Theorem 2 includes correlation zero.

For each packet whose magnitude exceeds $b$, the new pair uses the original rules. The converse is exact because the exterior scheduler sends the larger magnitude. For a smaller or equal packet the index specifies whether the two signs agree, recovering the missing sign. This decoder has no access to the other value. All tests are measurable. With either of the two conjectured estimators used outside the square, the new estimator always copies the transmitted coordinate, as in the later identity restriction (16). Sign choices on axes cause no defect, since predicting either sign for a missing zero gives the same squared loss.

On a uniform square the two magnitudes are uniform on $[0,b]$ and independent of the signs. Thus the selected index leaves a uniform missing magnitude, with risk $b^2/12+(c-b/2)^2$. The manuscript's swap identity is valid separately at every point of the square. At $b=1/4$ the normal density lies between $15/(32\pi)$ and $1/(2\pi)$. Integrating the product lower bound on the old loss and using $c=b/2$ gives exactly $1/(6144\pi)$ as a lower bound on the saving. The old risk is finite by Gaussian second moments, and the modified loss is bounded on the square and unchanged elsewhere.

The same uniform-square calculation for max scheduling gives a conditional mean of zero on each omitted symmetric section. Alternatively the mean of the smaller squared magnitude is $\int_0^b 2t(1-t/b)^2\thinspace dt=b^2/6$. This establishes the lower bound for arbitrary decoders, even if they introduce error in the observed coordinate. If $m\le p\le B<2m$ on the square, comparison of the two area integrals gives a saving at least $b^4(2m-B)/3$. Continuity at the origin supplies the pair of bounds on every sufficiently small square. Under the specified Gaussian parameters the determinant is positive and the soft fill is bounded in magnitude by the packet magnitude. Hence the extension applies with finite risk.

## Sharpness, equality and localization

Each first-index section contributes at most $2t$ length to success at Euclidean tolerance $t$. Applying the same argument for the other index gives probability at most $\min(1,2t/b)$. With sign scheduling and a midpoint estimate the absolute error is uniform on $[0,b/2]$, attaining every bound simultaneously.

For squared loss, section lengths on the two copies of $[-b,b]$ have mean $b$. A section of length $\ell$ has integrated squared error at least $\ell^3/12$, with equality only for an interval centered at the estimate up to null sets. This follows by exchanging equal measures inside and outside that interval, even if the centered interval extends beyond the ambient square. Strict convexity forces length $b$ on almost every section, and the transmitted coordinate must be copied. This gives risk at least $b^2/12$.

For clarity on the equality argument, let $a(x)$ denote the left endpoint of a first-index vertical interval. It belongs to $[-b,0]$ almost everywhere. At almost every negative height $y$, the first-index horizontal section is $\lbrace a\le y\rbrace $ up to null sets, since $a+b\ge0$. Its length is $b$. Taking decreasing and increasing sequences of good heights gives $|\lbrace a=-b\rbrace |=|\lbrace a<0\rbrace |=b$, respectively. Thus the two endpoint classes partition the base up to null sets. Second-index horizontal sections at negative and positive heights show the two classes are intervals up to null sets. They must be opposite halves. Both assignments attain the bound, with midpoint fills fixed almost everywhere under their packet laws. No additional equality case arises from zero-probability packets.

Finally, for the risk restricted to the square, the infimum over all pairs is at least $4b^2m\cdot b^2/12$, and the midpoint rule costs at most $4b^2B\cdot b^2/12$. Conditioning on the square divides both by the same probability. The ratio tends to one. This comparison needs no existence theorem for an optimizer under the perturbed density.

## Independent quantitative calculation

The baseline has risk $1-2/\pi$, by factoring the difference of squares into independent centered Gaussian sum and difference, each of variance two. For $b=5/3$ and $c=2/3$, set $A=\int_0^b e^{-x^2/2}\thinspace dx$ and $R=e^{-b^2/2}$. Integrate the old loss on the two triangles of the positive quadrant. The inner integral of $y^2 e^{-y^2/2}$ up to $x$ equals $\int_0^x e^{-y^2/2}\thinspace dy-xe^{-x^2/2}$. Thus the old quadrant integral is $A^2-1+R^2$. The new quadrant integral, averaged over the signs, is $A((1+c^2)A-bR-2c(1-R))$. The difference is

$$
D=R^2-1+A((b-2c)R+2c)-c^2A^2 .
$$

I used exact fractions with $R_n=\sum_{i=0}^n(-b^2/2)^i/i!$ and $A_n=b\sum_{i=0}^n(-b^2/2)^i/((2i+1)i!)$. Odd and even Taylor truncations give lower and upper bounds. All terms in the positive part are monotone here since $b-2c=1/3$. Substituting $R_{11},A_{11}$ there and $A_{12}$ in the negative quadratic gives a rational lower bound exceeding $0.09670001$. Independently, I evaluated the manuscript’s degree 11 and 10 expression by integrating twice over the triangle $0\le y\le x\le b$ for the old loss and over the square for the new loss. The difference is

$$
\frac{19417488921852413661088139675}{200884339387535202318997389312}>\frac{483}{5000}.
$$

The manuscript's two moment formulas, Taylor signs and factor $2/\pi$ are correct. Even the weaker $483/5000$ bound and $\pi<22/7$ give risk less than $16619/55000<0.3022$.

## Readability and requests

The manuscript meets the graduate-reader standard. The one-packet constraint, sign table, worked example and ordering of results make the main insight accessible. The small square and the larger performance example serve distinct purposes. The argument for sharpness explains why sections are useful, and the calculations can be checked without formal verification. I found no need for extra machinery or a notation table.

1. **Clarify the uniqueness statement.** Say “Up to null sets, exactly two schedulers minimize expected squared loss” and identify the relevant packet law for the estimator. The current wording follows the tolerance claim and can be read as uniqueness for a fixed tolerance. That stronger reading fails, for instance at $t=b$ where max scheduling with zero fill also succeeds surely. The squared-loss proof is sound.
2. Write the two endpoint set measures explicitly in the equality argument. This makes the passage from almost every negative height to two endpoint classes easy to follow. Use “infimum of the risk restricted to the square” in the local ratio statement to avoid suggesting an unproved attainment claim.
3. State explicitly that at $\rho=0$ the numerator of (14) vanishes by oddness, and that Theorem 2 includes zero. This makes the scope of the single counterexample transparent. A brief explanation that $15/16$ and the product bound leave a positive margin would connect the constants to the proof. If desired, mention that the larger $b,c$ are convenient rational choices with no claim of optimal tuning.

The attribution to [the 2018 preprint, Remark 2](https://arxiv.org/pdf/1804.01709v1#page=6), the binary construction of [Boda and Narayan, Example 2, (24)](https://user.eng.umd.edu/~prakash/papers/Boda_Narayan_IT_2017.pdf#page=5), the validation comparison in [Vasconcelos and Zhang, Table I](https://arxiv.org/pdf/2405.10892v1#page=6), and the distinction from [the two-receiver model](https://arxiv.org/pdf/1908.06070v1#page=5) agree with the cited sources. I did not assess research priority.

## Subsequent inspection of the formal statement and proof sources

**The formal statement matches the stated disproof.** In `GaussianClaim.lean`, `Sensor.Claim` uses a Boolean index with true for sensor 1, a packet carrying exactly the chosen real value, and an estimator whose only argument is that packet. The benchmark handles ties correctly. The risk integrates the sum of squared coordinate errors over Lebesgue measure on the plane with density $e^{-(x^2+y^2)/2}/(2\pi)$. This is a direct specification of the independent standard normal law. Both weighted losses must be integrable, so a default value assigned to a divergent integral cannot create the comparison.

In `GaussianResolution.lean`, `Sensor.resolution` supplies the concrete witness from `GaussianPolicy.lean`, including the correct sign convention and threshold. That file gives the two measurability checks for each pair and the interior and exterior identities. `GaussianIntegrability.lean` uses the common bound $x^2+1$ on the unweighted losses, valid on the square by boundedness and outside by the minimum formula. `GaussianMoments.lean` supplies the one-dimensional moments $1/96$ and $1/384$. `GaussianComparison.lean` bounds the unnormalized old square integral below by $15/96^2$ and the new one above by $1/768$. Their difference is at least $1/3072$ before normalization. The final theorem asserts strict improvement.

This covers the full counterexample to (8) for the Theorem 1 pair. It also refutes the joint assertion in Remark 3. Identifying the Theorem 2 soft estimator with the mean estimator at zero correlation is a separate paper observation. I found no formal definition of the soft estimator or proof for all correlations in these files. The final theorem does not assert the numerical margin, density extension, uniform optimality, equality cases or large-square bound. The manuscript correctly distinguishes these claims. I inspected source text only and made no Lean build, axiom audit or independent kernel check. I also inspected and ran `python3 compare.py` on the anonymized copy. Both printed checks passed and agree with my independent calculations.

## Response to the review, 29 December 2026 UTC

The revised Theorem 5 identifies the two schedulers as the minimizers of expected squared loss and specifies the packet law for estimator uniqueness. It makes no uniqueness claim at a single error tolerance. The proof gives the measures of the endpoint sets, and the local comparison uses the infimum over competing policies. Section 1 identifies the soft estimate at zero correlation. Theorem 2 explains the choice of the small square. Section 5 distinguishes convenient rational parameters from an optimal tuning claim. The anonymous agent review above is separate from the [executed build and kernel checks](verification.md).
