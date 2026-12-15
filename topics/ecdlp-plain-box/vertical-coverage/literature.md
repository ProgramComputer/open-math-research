# Source, eligibility and scope

## The original question

Kaarel Kaarelson, [*A Fast Algorithm for Elliptic-Curve Discrete Logarithms*, version 2, November 1, 2026, §11, problem 1, printed p. 56](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/v2/paper.pdf#page=56), asks for coverage bounded below on the given model with no change of coordinates. The short-form question on p. 56 is read with [Definition 3.1, p. 13](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/v2/paper.pdf#page=13) and [Theorem 3, p. 28](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/v2/paper.pdf#page=28).

For each fixed order $r\ge2$, is there a positive fraction depending only on $r$ covered for every sufficiently large prime and every prescribed nonsingular short Weierstrass model? Targets must have generic decompositions into $r$ affine points with short abscissas. Each successive addition has affine inputs with unequal abscissas. Section 5.3 on p. 25 uses $[1,\lfloor p^{1/r}\rfloor]$ and the search definition also permits zero. At order two the former is a subset of the latter. Adding zero can contribute at most $8\lfloor\sqrt p\rfloor$ extra targets by choosing a slot and both ordinates.

## Comparison with existing methods

* Kaarelson's Proposition 5.6 and Theorem 3 fix a curve and vary its presentation by $(A,b)\mapsto(u^4A,u^6b)$ for a uniform nonzero $u$. They give a lower tail for all fixed orders on the short interval. At $A=0$, averaging those estimates over sixth-power orbits already gives an interval result across nonzero $b$. At $A\ne0$ fixing the linear coefficient admits at most four scaling parameters from each starting curve, so the exceptional fraction under scaling does not bound the exceptional fraction along the fixed-coefficient family.
* [Diana Sulmone, *Factorial coverage and additive energy of short elliptic-curve intervals across primes of reduction*, v1, December 7, 2026](https://hexagonmath.org/2612.00647v1) studies a fixed integral model over varying reduction primes. The preprint reports density-one bounds. Its quantifiers leave the fixed-prime family studied here open. This description does not certify its proof.
* [Igor Semaev, *Summation polynomials and the discrete logarithm problem on elliptic curves*, 2004/031](https://eprint.iacr.org/2004/031) supplies the classical summation polynomial. The expression $Q_t(z)-4bL_t(z)$ here expands to the third summation polynomial displayed on p. 25 of Kaarelson v2. Our proof derives the needed direction by chord algebra. The new step investigated here is separation of unordered input pairs by the pole and the leading coefficient, followed by counting collisions as $b$ varies. The complete quadratic character correlation and the second-moment argument are standard.
* The [earlier cubic-family result](../cubic-moments/README.md) counts inputs in a prefix for $A=0$. An abundance of inputs alone does not give a lower bound of the desired size for distinct targets.

## Decision and search log

[Tracking issue #467](https://github.com/ProgramComputer/open-math-research/issues/467) records the screening and active owner. This milestone targets repeated sums, the second obstruction after sparsity of the input set. A bound for most coefficients gives coverage on a family of prescribed sets, including sets without interval structure. A full resolution needs a bound for every prescribed nonsingular curve and every fixed order, or a sequence violating that claim. There is no claim about the security of an individual curve.

The test was whether two different unordered pairs could have the same output abscissa at more than three common shifts once equal cubic values were removed. The review point was an effective exceptional-set bound at the square-root scale or a structural degeneracy of the proposed incidence argument. The proof yields the former. The next question is how to bound simultaneous collisions at one prescribed parameter for an interval. An arbitrary set can avoid all inputs for one parameter, as the [exact example](examples.md) shows.

December 14, 2026 (US Central), initial and prepublication searches included the following.

* Web, arXiv-indexed results and Hexagon for “Kaarelson plain box coverage”, “Sulmone factorial coverage”, “Semaev varying family cubic sumsets”, “elliptic curves sumsets abscissas additive energy average” and “fixed A varying B prescribed model”. The closest claims found were the dilation and reduction-prime results above.
* [GitHub issues](https://github.com/search?q=Kaarelson+%22plain+box%22+coverage&type=issues) and [repositories](https://github.com/search?q=Kaarelson+coverage&type=repositories) using the author, plain box, coverage and additive energy. Checked the [source repository](https://github.com/kaarelkaarelson/fast-ecdlp/tree/d1deb5abe008e981206ed58cbd83012b6afc3740/v2) and the existing issue.
* Indexed [X search](https://x.com/search?q=Kaarelson%20%22plain%20box%22%20coverage) including the queries “site:x.com Kaarelson coverage plain box elliptic curves” and the author and problem terms above. Searches were limited by public indexing. They do not cover all posts, private work, unindexed PDFs or every equivalent formulation.

I found no source settling the full prescribed-model question or stating this inequality for fixed $A$ and arbitrary sets. These searches do not establish priority.
