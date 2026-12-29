# Two reclaimers and the cut convention

Angelelli, Kalinowski, Kapoor and Savelsbergh, [Conjecture 1, §5.1.2](https://arxiv.org/pdf/1402.4178v2#page=15), compare the best makespan under contiguous assignments with the unrestricted optimum. Their preceding indices begin at one job per pad. Their examples and split algorithm also give reason to examine zero cuts. The two conventions lead to different answers.

## The three-job example

Set $L=200$ and $s=20$. The two pads carry $[190,199],[199,200]$ and $[189,198]$. Measure time in ticks of $1/20$ units. The unrestricted routes have these consecutive time and position pairs.

| Machine | Breakpoints |
|---|---|
| Left | $(0,0),(199,199),(219,200),(419,0)$ |
| Right | $(0,200),(11,189),(191,198),(193,200),(219,200),(220,199),(400,190),(410,200),(419,200)$ |

Left serves the second job on the first pad during ticks 199 to 219. Right serves the second pad during ticks 11 to 191, and the first job on the first pad in reverse during ticks 220 to 400. The gaps at joint breakpoints are nonnegative. Each gap is affine between consecutive breakpoints.

Every prefix assignment with a nonempty left side sends left to at least 198 and requires a job of length nine. This uses at least $396+19\cdot9=567$ ticks. Since $3\cdot567>4\cdot419$, the factor $4/3$ fails. Both comparison routes serve jobs, so requiring both machines to work also fails.

The zero-cut convention escapes the example. Right can do everything in 383 ticks. The general argument for that convention must allow empty cuts and coordinate the two machines when their assigned ranges overlap. This is a separate written result.

## Inclusive cuts

[Sections 3–6](paper.pdf#page=4) use individual travel budgets and then charge the delay from an overlap between the two working ranges. A sweep treats short jobs. Long jobs force additional time in a reference schedule, which pays for a different choice of cuts or for extra turns. [Section 7](paper.pdf#page=11) scores all cut pairs by prefix sums and reconstructs only the winning route. The general upper bound and the family proving sharpness are on paper. The [Lean verification](verification.md) covers the negative statement above.
