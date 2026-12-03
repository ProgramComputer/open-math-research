# Independent scalar review for cutoffs 200 through 249

The additional nine slabs use the same original determinant comparison
for $k\ge200$ and $6k\le n\le15k$. The cutoff range
$200\le k\le249$ and strict aspect inequalities give 100,975 further
pairs in the intended decomposition. Each cutoff contributes $9k-1$
old sizes. The smallest and largest old sizes are 1201 and 3734.
[Supplying argument](https://github.com/ProgramComputer/open-math-research/pull/413)

The independent agent-assisted review recomputed the exponential
coefficients from truncated powers with outward rounding on the
$2^{-44}$ grid. It used the original pair at sizes $n$ and $n+1$ and
checked that the count excludes the aspect-six and aspect-fifteen
boundaries. The smallest independent margin is 125196 millionths on
$[14,15]$. The corresponding production floor is 125189 millionths.
All nine independent floors meet the production bounds.

| Aspect | Production floor | Independent floor |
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

The reviewer's fixture names the tested cutoff cap 249 and uses a
different region label. The angle floor is zero, so that cap does
not enter the scalar calculation. The remaining fields agree.
The following pinned command replays the estimates directly from [the supplemental fixture and interpreter](https://github.com/ProgramComputer/open-math-research/tree/a4f16eef6759df4fecfc59434b1efc759f59f5d9/topics/long-cycle-excedances/marked-regular-cutoff).

~~~sh
pin=a4f16eef6759df4fecfc59434b1efc759f59f5d9
folder=topics/long-cycle-excedances/marked-regular-cutoff
review_dir=$(mktemp -d)
git show "$pin:$folder/review_occupancy.py" > "$review_dir/review_occupancy.py"
git show "$pin:$folder/occupancy-200-results.json" > "$review_dir/occupancy-results.json"
python3 -B "$review_dir/review_occupancy.py"
~~~
