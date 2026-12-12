# Prefix moments for the j=0 short Weierstrass family

## Exact scope

Let $p>3$ be prime, $H=\lfloor\sqrt p\rfloor$, $0\le h\le H$, and let $W_b(h)$ count the solutions of $y^2=x^3+b$ in $\mathbb F_p$ with integer representative $1\le x\le h$. This counts affine points with their multiplicities over each abscissa. Let $\chi$ be the quadratic character with $\chi(0)=0$. If $p\equiv1\pmod3$, write $p=u^2+uv+v^2$ for the unique positive unordered norm pair $u<v$, and set $I_h=1$ when $v\le h$. Set $I_h=0$ otherwise, including every $h$ when $p\equiv2\pmod3$. The statement is

$$
\sum_{b\ne0}(W_b(h)-h)^2
= p(h+2I_h)-h^2-\left(\sum_{x=1}^h\chi(x)\right)^2.
$$

For every $b_0\ne0$, the orbit $C=b_0(\mathbb F_p^\times)^6$ has size $(p-1)/d$ for $d=\gcd(6,p-1)$. For every $\delta>0$, the fraction of $b$ in $C$ with $|W_b(h)-h|\ge\delta$ is at most the displayed second moment divided by $|C|\delta^2$. The bound follows by restricting the global sum of nonnegative squares and applying Chebyshev about $h$. It is an upper bound on the orbit moment, while the moment identity is exact across all nonzero coefficients. Uniform scaling factors $u\in\mathbb F_p^\times$ induce uniform models in $C$ because all fibres of $u\mapsto b_0u^6$ have size $d$. For the isomorphism criterion, see [Husemöller, Elliptic Curves, classical Weierstrass form](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Husemoller.pdf#page=97).

For $h\ge1$, the orbit average of squared deviations is at most $d(h+2I_h)$. Indeed $h^2\ge h+2I_h$ when $h\ge2$, and $I_1=0$. Thus for deviations at least $\varepsilon h$ the fraction is $O_\varepsilon(1/h)$, and in particular $O_\varepsilon(1/H)$ at the endpoint. For $H\ge10$ and $\varepsilon=1/2$, the uniform upper bound improves to $28.8/H$ from $56/H$ using $d\le6$ and $H+2\le1.2H$. A good model with at least $h/2$ counted affine points has at least $h/4$ admissible abscissas, since each abscissa contributes at most two. These claims concern one prefix at a time.

## Primary-source comparison and review decision

Kaarel Kaarelson, [A Fast Algorithm for Elliptic-Curve Discrete Logarithms, v2](https://github.com/kaarelkaarelson/fast-ecdlp/blob/main/v2/paper.pdf#page=56), November 1, 2026, §11 Problem 1, printed p. 56, asks whether the plain box on the given model already has coverage bounded below. Theorem 3 on p. 28 is for a random isomorphic model and additionally controls additive collisions to deduce coverage. On p. 27, Lemma F already supplies a coefficient-class lower-tail bound of $56/X$ for $A=0$, with $X\le\sqrt p$ and $p\ge100$. It explicitly proves at most two **distinct ordered** cube collisions within the interval, using a determinant argument and the quadratic form $a^2+ab+b^2$, and reports numerical squared-moment checks through $p=20011$. The v2 PDF was read directly from the author's repository. Its SHA-256 was `eacf5acb66cedbd7eb656580322c9770d72f47ad6d95412e3d4e5c87309f696d`. See [repository issue #467](https://github.com/ProgramComputer/open-math-research/issues/467) for the established problem.

What changes if we succeed? The exact global moment identifies the prefix where the collision correction first appears and gives a smaller explicit exceptional fraction for point-input counts in each $j=0$ isomorphism class, with an elementary proof valid for every $p>3$. Kaarelson already proved the $O(1/H)$ concentration rate. This gives no bound for a prescribed individual member and no coverage or collision-energy result for group sums. No practical decision or performance improvement is claimed.

What can we learn quickly? The distinct-shift quadratic correlation yields $-1$ for different cube values and $p-1$ for equal cube values. The classical Eisenstein norm representation settles existence and uniqueness of the exceptional pair at $H$, giving its threshold for all prefixes. Subtracting the singular $b=0$ term completes the identity. Restricting the square sum gives the orbit bound. The exact-count script independently enumerates point solutions, tests all prefix identities and examines thresholds for every orbit.

When do we move on? The exact identity and improved constants discharge this limited milestone. The related issue remains open. A new round is justified only if it addresses a prescribed-model obstruction or a distinct coverage obstacle. The exact threshold is a corollary of classical arithmetic, and the independent evidence favors a supporting note over a standalone novelty claim.

## Literature and retrieval

See [detailed searches](searches.md) for detailed searches and related work on Birch's moments, coefficient-line moments, short quadratic character sums, and cube discriminators. The follow-up search on 2026-12-11 included:

- `elliptic curves sixth powers short interval second moment j=0 concentration twist`
- `site:github.com "short interval" "sixth powers" "elliptic" "second moment"`
- `site:x.com "elliptic" "short intervals" "second moment" "isomorphism"`
- `The Mathematics Student Schumer incongruence archive 58 1990`
- `A Fast Algorithm for Elliptic-Curve Discrete Logarithms Kaarelson plain box Problem 1`

The indexed GitHub and X searches yielded no matching exact prefix identity or sharper orbit bound. Native X, nonindexed material and login-gated sources remain outside this check. The closest overlap found is Kaarelson's own Lemma F. Donepudi, Li and Zaharescu treat whole-field coordinates in their coefficient-line moment results, and the two-shift correlation is classical. The absence of a search hit does not establish priority.

Peter Schumer's “On the incongruence of consecutive cubes,” *The Mathematics Student* 58 (1990), pp. 42–48, is cited in the primary discriminator literature and likely uses related binary quadratic forms. The journal's current [online issues list](https://www.indianmathsoc.org/ms_issues.html) starts at 2007. Azim Premji University's archive lists both [issues 1 and 2](https://schoolbooksarchive.azimpremjiuniversity.edu.in/handle/20.500.12497/11809) and [issues 3 and 4](https://schoolbooksarchive.azimpremjiuniversity.edu.in/handle/20.500.12497/11808), but the accessible item responses exposed no attachment link. This is a lead for retrieving the paper through the archive, its published contact, or interlibrary loan. The precise overlap with Schumer's argument remains unverified. No originality claim is made for the cubic collision.

## Reproduce the independent computation

Run `python3 verify_prefixes.py --max-prime 997`; the script only uses the standard library. It enumerates the square fibres by iterating over every $y$ in the field and uses those counts to evaluate the defining equation for every coefficient and required abscissa. It enumerates modular cube-pair collisions separately from the norm equation, and partitions every nonzero coefficient by direct enumeration of sixth powers. All attained positive deviation thresholds in each orbit are checked by integer arithmetic. This covers intermediate positive real thresholds since the exceptional count is constant between attained thresholds and the bound decreases up to the next attained threshold. [Run log](finite-check.txt).
