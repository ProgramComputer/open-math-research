# One determinant bound from the occupied pole coefficients

The original strict-excedance rows are $E_{n,k}$ and $E_{n+1,k}$, with the same cutoff on cycle lengths. In the normalization of the [topic README](README.md), the following positive lower bounds hold for their determinant when $S=\sin\theta>0$, $\cos\theta\ge0$, and $nS^2\ge6/5$. Each bound is in millionths. The fourth group also requires the indicated lower bound on $kS$. [Exact calculation](occupancy_certificate.py) · [Machine-readable records](occupancy-results.json)

| Range | Slabs | Margin floor |
| --- | ---: | ---: |
| $n=3k-1$, $n\ge251$ | 1 | 144486 |
| $3k\le n\le4k$, $n\ge251$ | 4 | 164701 |
| $4k\le n\le18k$, $k\ge250$ | 14 | 80704 |
| $251\le n\le999$, $4k\le n\le20k$, $kS\ge7$ up to aspect $7$ and $kS\ge5$ from aspect $7$ | 127 | 461968 |

Both ranges stated at aspect $7$ include equality. The latter bound applies there as well. The first three groups give the required middle determinant at every admissible angle. The fourth group supplies the high-angle part of each indicated case. The [transfer to original interlacing](https://github.com/ProgramComputer/open-math-research/pull/415) and the [tracking issue](https://github.com/ProgramComputer/open-math-research/issues/4) describe the remaining formal work.

Nine supplemental all-angle slabs cover $k\ge200$ and $6k\le n\le15k$ with the same determinant estimate. The smallest lower margin is $125189/10^6$ in the last slab. There are 100,975 pairs with $200\le k\le249$ and $6k<n<15k$, since each cutoff contributes $9k-1$ lower sizes. The original 146 arithmetic records retain their indices. The supplemental kernel replay and transfer to full root lists are pending. [Supplemental exact records](occupancy-200-results.json) · [Independent arithmetic review](cutoff-200-review.md)

**Formal verification**　🟨 Partial · Lean 4. Lean checks the [original bin mass](OccupationBin.lean), the [signed pole sums](OccupationLinear.lean), the [common product bound after a marked factor is removed](OccupationCosts.lean), the [ordinary row weights](OccupationRow.lean) and the [actual forced degree](OccupationMarkedBin.lean). The [cutoff-atom support and factorial estimate](AtomDegree.lean) handle products with no marked factor. The [uniform bound for omitted poles](OccupationUniform.lean) and the [geometric bounds for a rational slab](OccupationParameters.lean) have also compiled. These checks use pinned Lean 4.33.1 and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The final comparison of all five costs with the determinant and its transfer through each applicable slab are still in progress. [Arithmetic replay](https://github.com/ProgramComputer/open-math-research/pull/418)

For a finite set of signed odd poles with distinguished pole $a$, assign an occupied degree $s\ge k$ the integer $b=\lceil4s/k\rceil$. On products of total degree $t$ and total bin $b$, we have $4t\le kb\le5t$. The coefficient mass of a single bin at pole $p$ is bounded using the original cutoff probability differences. The four bins covering $k<s\le2k$ telescope. The bin ending at $2k$ also contains the isolated jump there. Subsequent bins have the factorial bound of the original probability recurrence. [Existing Lean bin masses](../lean/sine-comparison/PrimitiveCheckerMass.lean)

Write $L\le n/k\le X$, $K\le k$, $U\le nS^2$ and $A\le kS$. Let $e=\min(16,\lfloor(K-1)/2\rfloor)$ and

$$
W(p,g)=\bigl(1+(p^2-1)Ug/(2eX)\bigr)^{-e}.
$$

For $m\ge 2e$ and $m\ge gk$, Bernoulli's inequality gives $|\cos\theta+ipS|^{-m}\le W(p,g)$. For $m=n$ take $g=X$ by the load bound directly. At retained poles $|a|<33$, the sum of $W(p,g)/|p-a|$ over all other poles uses the retained head and one half of the omitted tail. The tail, even when weighted by $|p|$, is at most $T=2\cdot33^3W(33,1-1/K)$, by the telescoping comparison in the [whole-bin proof](README.md). This includes windows omitting some retained poles.

Let $l_b/G$ majorize the total primitive mass in bin $b$ and put $c_0=G=10^{10}$. Nonnegative bin coefficients imply that the product of distinct pole factors is bounded coefficientwise by the exponential of their linear sum. Its coefficients are bounded by the integer recurrence

$$
c_b=\left\lceil\frac{\sum_{j=4}^b j l_j c_{b-j}}{bG}\right\rceil.
$$

The old value and the regular successor jump use $g=\max(1,L-b/4)$. The old probability is bounded by the larger of $1/g$ and the existing probability constant for $r\ge2k$. The regular jump is bounded by $1/g$ when $g<2$ and by $1/(2\lfloor g\rfloor!)$ otherwise, after scaling by $k^2$. The row $n=3k-1$ uses $2kd_n>1$. All other listed rows use $2kd_n>547/500$.

At the isolated successor jump the product degree is $n+1-k$. If a regular occupied factor is selected, fix all other degrees. Their total bin $b$ gives the forced degree $s>gk$ with $g=\max(1,L-1-b/4)$ and leaves the marked coefficient a single possible degree. Its probability bound is the regular-jump bound above. Sum the possible marks and use $c_b/G$ for the other factors. The all-cutoff choices require $n+1-k=hk$. They have distinct labels and cost at most $(J_a/A)^h/h!$ before multiplication by the outer factor $1/S$, where $J_a$ is the gap sum at $g=1-1/K$. In particular $h=2$ occurs at $n=3k-1$. For omitted distinguished poles, the total primitive mass is at most $(11/4)J_*/A$, with $J_*$ the full uniform radial sum divided by two. The exponential cap and $T$ bound the full omitted contribution. [Independent derivation](occupation-review.md)

Run the following commands in this folder with ordinary Python 3.

~~~sh
python3 -B occupancy_certificate.py
python3 -B review_occupancy.py
python3 -B occupancy_certificate.py --cutoff-200
~~~

## Matching high-angle slabs to the archived intervals

For $251\le n<1000$ and $4k\le n<20k$, the slab needs $k\sin(\theta)\ge a$, with $a=7$ for $n<7k$ and $a=5$ otherwise. Set $y=3141592j/(1000000n)$ at phase rank $j$. Since $y\le j\pi/n\le\pi/2$, the following rational test suffices at the left endpoint of this cell and every later complete cell.

$$
a\le k\left(y-\frac{y^3}{6}+\frac{y^5}{120}-\frac{y^7}{5040}\right).
$$

The seventh-degree polynomial bounds $\sin y$ from below on the positive half-axis. Four integrations starting with $\sin y\ge y-y^3/6$ give the inequality. The sine is increasing from this endpoint to the center. The entrance checker clears the positive denominators and uses integers throughout. [Lean argument](OccupationPhaseEntrance.lean)

Starting at $\lfloor7\sqrt{n}/20\rfloor+1$, the integer scan finds an entrance in **all 93,702 pairs**, at rank at most 33. In 11,556 pairs the first rank already passes. The remaining pairs require 519,439 earlier cells. Every one occurs in the contiguous archived prefix for its original $(n,k)$, which contains 540,468 cells in total. The scan verifies the checksum of the archived stream and checks contiguity in each pair. The pairwise entrance checksum is `f0d003ad6eaeca251cc85a7ac775ce54d6e6cb8fbf48197f54f24d56b9d83be1`. Reproduce it with `python3 -B check_phase_entrances.py` in this folder. [Exact scan](check_phase_entrances.py) · [Archived angular enclosure checks](../lean/angular-interlacing/angular-fences.md)

This computation locates the required lower ranks. The full root proof must also check the original polynomial signs and the placement of each selected bracket, and apply the appropriate slab above the entrance. [Root transfer under these hypotheses](OriginalOccupationPhaseWindow.lean)

## All-angle bounds with smaller cutoffs

The same rational determinant estimate stays positive on each interval $[j,j+1]$ for $4\le j\le17$ under the following sufficient cutoffs.

| Lower aspect $j$ | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum $k$ used | 72 | 72 | 74 | 79 | 87 | 98 | 105 | 119 | 134 | 149 | 166 | 184 | 203 | 223 |

For example, when $1000\le n$ and $4k\le n\le10k$, one has $100\le k$. The first six rows of the table therefore cover this entire region. The smallest certified margin across all fourteen slabs occurs on $[13,14]$ at cutoff 149. The primary calculation gives $52/10^6$. The independent calculation with binary outward rounding gives at least $83/10^6$. Both include the contribution from every omitted pole. [Machine-readable bounds](occupancy-adaptive-results.json) · [Independent calculation](review_occupancy.py)

Reproduce the two calculations in this directory.

```sh
python3 -B occupancy_certificate.py --adaptive-cutoff --json | cmp - occupancy-adaptive-results.json
python3 -B review_occupancy.py occupancy-adaptive-results.json
```

The original-root theorem for these rows now compiles on the pinned native build. The selector uses both endpoints of each aspect interval. See the range verification below for the disjoint count.

## Testing the radial and angular floors at the same phase

At an entrance rank $e$ let $v/G$ be a positive rational lower bound for $\sin(e\pi/n)$ supplied by the degree-seven sine inequality. For every later angle $\theta$ up to $\pi/2$, monotonicity gives $v/G\le\sin\theta$. A slab with radial floor $u$ and angular floor $A$ therefore applies when

$$
uG^2\le nv^2,\qquad AG\le kv.
$$

These comparisons allow different amounts of radial and angular decay at the same aspect. The auxiliary integer 8 and the denominator in each scalar record encode $u=\max(6/5,64L/D)$, where $L$ is its lower aspect and $D$ its denominator. The explicit rational $A$ in that record is the physical angular floor. Lean checked the transfer of both inequalities to an actual angle, using its usual three axioms. [Lean theorem](OccupationPhysicalEntrance.lean)

The exact scan first removes the fourteen all-angle regions above. In $251\le n<1000$ and $4k\le n<13k$, this leaves 25,447 pairs. For those pairs the earlier angular rule requires 183,024 archived lower cells. Eighteen rational slabs reduce that count to 43,303, with 3,033 pairs passing at the first rank. Both counts use identical pairs, and every retained rank occurs in its original archived prefix. The independent scalar computation gives a minimum reserve of $2101/10^6$. The reductions count the remaining finite sign obligations. The sum over poles and its original-root transfer have compiled. Closing the physical ranges also requires the numerical slab certificates and the signed and located windows. [Scalar data](occupancy-physical-results.json) · [Rank scan](check_physical_phases.py) · [Independent scalar check](review_occupancy.py)

Run `python3 -B check_physical_phases.py` for the rank counts, `python3 -B check_physical_phases.py --slabs` for the scalar data, and `python3 -B review_occupancy.py occupancy-physical-results.json` for the second calculation. The ordered entrance records have SHA-256 `8e0efbaef8dbe40348c864826c93bc4b902a0a834030ca9c4ea48700a2f9b9a2`.

All 25,447 pairs have an explicit physical slab at the selected entrance. Reading every remaining dyadic from the authenticated archive gives 43,303 windows at 80 cutoffs, from 20 through 99. The exact rounded coefficient recurrence and the original tail bound pass all 173,212 endpoint tests using at most 16 coefficients per row. With the widths tested from 8 through 16, only 209 windows use all 16. The lower and successor rows have the same cutoff in every test. Run `python3 -B generate_physical_windows.py --estimate` to reproduce the width distribution. This is an exact computational check. The generated Lean modules at a cutoff require separate compilation and replay. [Generator and width check](generate_physical_windows.py)

The theorem `RepositoryQuotientAudit.original_occupation_determinant` now compiles with Lean 4.33.1. It sums the retained and omitted contributions, applies the positive rational reserve, and passes to the determinant of the original adjacent permutation enumerators. Its axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. Both the five boundary slabs and the fourteen aspect-dependent slabs now have original-root theorems on the native build. Hosted reproduction runs the same two checks. The reproduction commands below use the same project built by `verify_lean.py`. The arithmetic checker and generators are from research revision `d275bbd29f3e4e7736ffaf297f1a5ce3a5bfdee1`. [Determinant theorem](OriginalOccupationDeterminant.lean) · [Range verifier](verify_ranges.py)

```sh
python3 -Bu verify_ranges.py early "$project" --arithmetic-tree "$arithmetic"
python3 -Bu verify_ranges.py adaptive "$project" --arithmetic-tree "$arithmetic" --split-from 155
```

For the lower-size physical windows, the cutoff verifier regenerates the rounded permutation rows, locates both endpoints of every window in the appropriate open phase cell, and requires every rank preceding its entrance to occur. After `verify_ranges.py physical`, run `python3 -Bu verify_physical_join.py 20 "$project"` for the first cutoff. Full replay of these joined physical windows is pending. [Proof from the signed and located gaps](OriginalPhysicalLedger.lean) · [Cutoff verifier](verify_physical_join.py)


### Newly constructed windows above size 999

For $1000 \le n < 1400$ and $15k \le n < 18k$, the old ledger ends before most of the required sizes. A fresh calculation constructs 22,882 windows at all 5,334 pairs. Each of the 91,528 endpoint signs passes both an exact-coefficient test and a separate test on the 48-bit downward-rounded recurrence. Both tests pay for the entire omitted tail. The largest retained prefix has 20 entries. The program checks that every bracket lies in its required open phase cell. The ordered witness stream has SHA-256 `45c04d1010f30329062b4e033962563b06dc8053fec34465d6373aa63d9378a3`. [Exact construction and replay commands](check_high_physical_windows.py)

Three rational slabs suffice at the entrance. All three use radial load $2$. Their angular floors in increasing aspect order are $3$, $25/8$, and $25/8$. The independent convolution gives positive reserves of at least $26469/10^6$, $48706/10^6$, and $15122/10^6$, respectively. On Lean 4.33.1 the theorem `original_high_size_ledger_sign` proves the full polynomial sign from the exact integer comparisons and the rounded insertion row through size 16,384. The four-sign theorem `original_high_ledger_gap_prefix` preserves the cutoff and uses sizes $n$ and $n+1$. Both axiom reports contain only the three standard axioms. Individual numeral proofs and the full root lists for the rectangle require further replay. [Whole-polynomial sign](HighSizeLedgerSign.lean) · [Four-sign theorem](HighSizeLedgerGaps.lean) · [Independent slab arithmetic](https://github.com/ProgramComputer/open-math-research/pull/418)

```sh
python3 -B check_high_physical_windows.py
python3 -B check_high_physical_windows.py --slabs | sha256sum
python3 -Bu check_high_physical_windows.py --cutoff 56 --project "$fresh_sign_project"
python3 -Bu verify_ranges.py higher "$project" --arithmetic-tree "$higher_arithmetic" --split-from 187
python3 -Bu verify_physical_join.py 56 "$project" --higher
```

The second command regenerates the three-row fixture with SHA-256 `87117da43e7f025c998b00ae6c189ab43ebf83a7a309622d267f499a63228d84`. The directory `$higher_arithmetic` must include that fixture from revision `38b84fcf2d5d4e5eab06fe2ceb3ddc98fbbbc9f7` and the split arithmetic generator. The one-cutoff example has eight original pairs and 48 lower windows.


### Checked original ranges and remaining pairs

The native build at research revision `b5cdc54` compiled `RepositoryQuotientAudit.original_early_occupation_ranges` and `RepositoryQuotientAudit.original_adaptive_occupation_range`. The former covers the boundary $n=3k-1$ and $3k \le n \le 4k$. The latter covers each of the fourteen closed aspect bands at its stated lower cutoff. Both use $251 \le n < 10000$. The conclusions give strict negative-root interlacing for the quotient polynomials at $n$ and $n+1$, and weak interlacing for the original permutation enumerators. Each declaration reports only `propext`, `Classical.choice`, and `Quot.sound`. Separate invocations of the stock `leanchecker --verbose` on both endpoint modules exited successfully. The native compiler was Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. [Boundary theorem](OriginalEarlyOccupationRanges.lean) · [Adaptive theorem](OriginalAdaptiveOccupationRange.lean) · [Hosted reproduction](https://github.com/ProgramComputer/open-math-research/actions/runs/47005907084)

Among the 4,881,535 pairs previously outstanding in the literal cutoff-1000 criterion, the boundary $n=3k-1$ accounts for 916, the closed interval from $3k$ to $4k$ for 497,812, and the adaptive bands for a further 4,245,200. Two independent integer counts gave the same remainder of 137,607. Of these pairs, 13,701 have $n\le250$, 38,044 have $251\le n<1000$, and 85,862 have $1000\le n\le3995$. The largest remaining cutoff is 222. Run `python3 -B count_occupation_ranges.py` for the interval subtraction. These figures count the deductions named in issue #4. [Exact count](count_occupation_ranges.py) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/4)

The cutoff-20 and cutoff-50 pilots passed hosted compilation and kernel replay of the original polynomial signs. The remaining 78 lower-size cutoffs are partitioned into ten lanes, with at most two lanes running concurrently. Each completed cutoff retains its regenerated Lean sources, checked proof objects and hashes. The placement and root-list verifier can read such a bundle with `--signed-zip` and its independently supplied `--signed-sha256`. [Cutoff-20 proof build](https://github.com/ProgramComputer/open-math-research/actions/runs/47005907022) · [Cutoff-50 proof build](https://github.com/ProgramComputer/open-math-research/actions/runs/47002404337) · [Lane verifier](check_physical_lane.py)

### Original root lists at two physical entrances

The pinned native build checked the complete quotient and original root lists in these two ranges. The range hypothesis refers to the smaller permutation size. Both rows use the displayed cutoff.

| Cutoff | Lower sizes | Pairs | Dyadic brackets | Original sign checks |
|---:|---|---:|---:|---:|
| 20 | $251\le n\le259$ | 9 | 45 | 180 |
| 56 | $1000\le n\le1007$ | 8 | 48 | 192 |

In each generated namespace, `original_interlacing_in_ranges` states strict negative interlacing of the degree-$n-2$ quotient and its successor, and weak real interlacing of the original enumerators. A separate kernel computation identifies the list of checked sizes with the integer interval in the statement. Both declarations compiled using only `propext`, `Classical.choice`, and `Quot.sound`. The bundled `leanchecker --verbose` replay exited successfully for each terminal module on the Lean and mathlib pins above. The native checks used the regenerated signed source files, authenticated proof objects and the single scalar row used at each cutoff. [Root-list generator](generate_physical_join.py) · [Transfer from a certified set of slabs](CertifiedPhysicalRows.lean) · [Cutoff-20 signs](https://github.com/ProgramComputer/open-math-research/actions/runs/47005907022) · [Cutoff-56 signs](https://github.com/ProgramComputer/open-math-research/actions/runs/47007701973)

The two pilots remove 17 distinct pairs from the 137,607-pair count above. The updated interval checker reports 137,590 before deductions by separate finite-size and contour developments. Rebuild each endpoint in the checked project using the indicated numeric rows from arithmetic revision `f872cd05881c2b9219aa872f27a674c74683aa0b`. The verification workflow also gives the immutable archive identifiers and digests for reusing the signed inputs. [Reproduction workflow](../../../.github/workflows/long-cycle-marked-regular.yml)

```sh
python3 -Bu verify_ranges.py physical "$project" --arithmetic-tree "$arithmetic" --only 186 --split-from 169
python3 -Bu verify_physical_join.py 20 "$project" --used-rows
python3 -Bu verify_ranges.py higher "$project" --arithmetic-tree "$arithmetic" --only 189 --split-from 187
python3 -Bu verify_physical_join.py 56 "$project" --higher --used-rows
```

### Finite windows above size 3000

After the all-angle deductions, 13,950 pairs have $3001\le n\le3995$. Three independently checked rational slabs bring the entrance within three cells of the first middle rank. In increasing order of the number of required windows, the four pair counts are 5,385, 5,347, 3,093 and 125. For the 11,908 windows, exact insertion coefficients and independently rounded insertion rows passed all 47,632 strict endpoint tests, with certified angular placement. The widths 21 through 24 occur 3,920, 5,832, 1,958 and 198 times. These are exact computational certificates. The numeric inputs for the corresponding original-root Lean transfers are under verification. This fallback includes a generator for cutoffs whose entrances require zero signed windows. [Certificates and source generation](check_high_physical_windows.py) · [Scalar arithmetic](https://github.com/ProgramComputer/open-math-research/pull/418)

```sh
python3 -B check_high_physical_windows.py --upper
python3 -B check_high_physical_windows.py --upper --slabs | sha256sum
python3 -B check_high_physical_windows.py --upper --cutoff 222 --join-output "$fresh_directory"
```

The three-row fixture has SHA-256 `d798cc8563cf531dc6c66bb319e65f1e7d1f261878da79d53acd3089337b7604`. At cutoff 222, every one of the 221 entrances in the remaining interval is immediate.

### Outer range verification

At revision `d9d0eccbb08de6f4fe2b6432d28530d27850b9f1`, Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) with mathlib `0df444a360eaa60ab8c11dca51a86af692955474` checked `RepositoryQuotientAudit.original_all_sizes_outer_occupation` and `RepositoryQuotientAudit.literal_all_sizes_outer_occupation`. The former proves strict interlacing after division by $X$ and weak interlacing of the original rows. The latter gives complete factorizations of the literal permutation sums for $8\le k\le n$ with $223\le k$ or $3996\le n$. Both declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. [Theorems](OriginalOuterOccupation.lean) · [Literal definition](../lean/all-large-sizes/LiteralCycleLengthStatement.lean) · [Hosted build](https://github.com/ProgramComputer/open-math-research/actions/runs/47010353313)

The outer stage checked 566 tracked modules and generated two families of 328 amplitude modules each. The bundled checker replayed both amplitude roots and `OriginalOuterOccupation` successfully. The report archive has SHA-256 `ae0eef55252b64c5b186d089d38bb04d811ce3774cf003cf74d063c974e63b4e`. The range theorem combines previously checked deductions, so it contributes zero additional pairs to their union.

From this directory, use a fresh absolute project path and set `arithmetic` to the arithmetic subdirectory at revision `d275bbd29f3e4e7736ffaf297f1a5ce3a5bfdee1`. The workflow shows the optional reuse of checked arithmetic objects. [Reproduction workflow](../../../.github/workflows/long-cycle-marked-regular.yml)

~~~sh
python3 -Bu verify_lean.py "$project"
python3 -Bu verify_ranges.py early "$project" --arithmetic-tree "$arithmetic"
python3 -Bu verify_ranges.py adaptive "$project" --arithmetic-tree "$arithmetic" --split-from 155
python3 -Bu verify_outer.py "$project" --jobs 2
~~~
