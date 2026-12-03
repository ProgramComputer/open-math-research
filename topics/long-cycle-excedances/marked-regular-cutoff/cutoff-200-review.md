# Independent scalar replay for cutoffs 200 through 249

The nine aspect slabs use the unsplit, marked-regular determinant
comparison at $200\le k\le249$ and $6k<n<15k$. Its angular hypotheses
are the same as those of the supplying proof, namely
$\sin\theta>0$, $\cos\theta\ge0$ and $n\sin^2\theta\ge6/5$.
This note records arithmetic inputs to the original determinant
and makes no end-to-end Lean claim.

All counts refer to the old size $n$ and its successor $n+1$ at the
same cutoff. The strict aspect inequalities leave $9k-1$ old sizes
for each cutoff, so the total is

$$
\sum_{k=200}^{249}(9k-1)=100{,}975.
$$

The smallest and largest old sizes are 1201 and 3734. This set lies
above the original marked-regular sector ending at $n=6k$, below
the aspect-18 contour sector, and above the cutoff range of the
low-angle wedge. It is also below the earlier exponential-bin
dispatch threshold $k=250$. The strict endpoints exclude overlaps
with the adjacent case sectors. [Original marked-regular package](https://github.com/ProgramComputer/open-math-research/pull/413) · [Aspect-18 contour](https://github.com/ProgramComputer/open-math-research/pull/414) · [Low-angle wedge](https://github.com/ProgramComputer/open-math-research/pull/417)

The scalar ledger uses the original closure at source 447023d. The
independent interpreter recomputes the finite exponential through
truncated powers with binary outward rounding at resolution $2^{-44}$.
Its following floors, given in millionths, all exceed the production
floors.

| Aspect slab | Production floor | Independent floor |
| --- | ---: | ---: |
| 6–7 | 543668 | 543691 |
| 7–8 | 513892 | 513917 |
| 8–9 | 471945 | 471973 |
| 9–10 | 422489 | 422519 |
| 10–11 | 368247 | 368276 |
| 11–12 | 310754 | 310773 |
| 12–13 | 250821 | 250848 |
| 13–14 | 188905 | 188932 |
| 14–15 | 125189 | 125196 |

Run `python3 -B review_occupancy.py occupancy-200-results.json` in the topic folder to reproduce the nine independent bounds. The [supplemental record](occupancy-200-results.json) has SHA-256 `f4e2b69a188cd0b86c5f5aa8f356db4b6d4d06151647eb5cac8e8b94e9744d6d`. Its lower cutoff applies throughout $k\ge200$. The count above records only the indicated new interior pairs.

The independent arithmetic review was agent-assisted.
