# Independent review of the two companion theorems

**26 December 2026 · Agent-assisted mathematical and source review · Pass for both stated theorems.** I found no gap in the extension to slot-specific conversion laws or in either failure certificate. This addendum to the [original review](independent.md) covers the mathematics and the Lean source statements. It is a non-blind review. I did not rebuild the Lean sources, replay the exports or review the final manuscript here.

I used Table 3 and Definitions 6.1–6.2 on p. 19 of the [2 July 2011 preprint](https://citeseerx.ist.psu.edu/document?doi=9c2f0659f1fec5ff815c4e76bd849b3aa48b65e9&repid=rep1&type=pdf#page=19) of Johnson, Bar-Noy, Liu and Feng, [*Energy peak shaving with local storage*](https://doi.org/10.1016/j.suscom.2011.05.001). Section 9, p. 30, proposes limits on charging and discharging as a direction for research. The precise device class below is an extension. For the two alternative readings I retained the targets in Table 3 and the correction in the prose on pp. 17–18, which raises the purchase on shortage. I use one-based slots below.

## Charging and discharging limits

[The specification](lean/BPower.lean) and [`Shaving.Power.power_guarantee`](lean/BPowerResolution.lean) concern a full initial battery, no terminal constraint, an announced positive maximum effective demand $D$ and a known horizon $n$. The purchases are nonnegative. Slot $i$ has a nonnegative discharge limit $L_i$ and a function $f_i$ mapping demand minus purchase to withdrawal. The law depends on the slot, independently of the battery level. The inherited efficiency field in `Device` does not enter the general withdrawal calculation and may be set to one. The policy uses only laws and demands through the present slot. Its purchase is the maximum of zero, $d_i-L_i$ and the generalized Table 3 target. It permits disposal of surplus and charges the peak objective for this entire purchase.

I checked the following steps.

1. **Supports and thresholds.** The [support lemmas](lean/BSupport.lean) use $f_i(v)=v$ for $v\ge0$ and $f_i(v)\ge v$ everywhere. At each negative argument one can choose a touching global supporting line with slope in $[0,1]$. At nonnegative arguments use the identity line. Applying the lines at the two ends of $x\le y$ gives $0\le f_i(y)-f_i(x)\le y-x$. Thus the interval load $\sum_{j\in I}f_j(d_j-u)$ is continuous and nonincreasing in $u$. It is at most zero at $D$, and any $u$ with load at most $B$ satisfies $|I|u\ge\sum_{j\in I}d_j-B$. The infimum in the definition of the threshold is finite and attained on every nonempty interval, including when the load has flat portions. For $f_i(v)=\max(v,r_iv,-u_i)$ the supports on surpluses can be chosen from the last two lines. This includes $u_i=0$.

2. **The common budget.** Take a block of $m$ slots starting at the latest full start through an arbitrary endpoint. Renumber the block from one. At the chosen purchase $q_i$ take the support $w_i v-c_i$ touching at $d_i-q_i$. Evaluating the supporting inequality at zero proves $c_i\ge0$ even for the slope selected by choice in Lean. Set $C=\sum_i c_i$, $x_i=D-d_i$ and $y_i=D-\mu_i$, where $\mu_i$ denotes the least threshold on the block prefix through $i$. Use the supports on earlier slots and the identity lower bound at the current slot. Enlarging the earlier intercept sum to $C$ gives the [prefix bound](lean/BPowerBlock.lean)

$$
\left(1+\sum_{j<i}w_j\right)y_i
\le B+C+\sum_{j<i}w_jx_j+x_i.
$$

The intercept sum is used only in the proof. A surplus from a full start leaves the battery full even if charging is disabled. Such a first slot therefore ends the block and is safe. Otherwise the first weight is one. Let $H$ be the rule's fixed denominator on the block, so $H_m\le H\le H_n$. The target formulas and purchase floors imply $H(D-q_i)\le y_i$. The [weighted inequality](lean/BWeights.lean) with budget $B+C$ yields

$$
H\left(\sum_i f_i(d_i-q_i)+C+\sum_i w_ix_i\right)
\le \sum_i w_iy_i
\le H_m\left(B+C+\sum_i w_ix_i\right).
$$

The quantity multiplying $H_m$ is nonnegative. Replacing $H_m$ by $H$ and cancelling gives total withdrawal at most $B$. The [state induction](lean/BPowerState.lean) uses the absence of earlier saturation inside this block to convert that bound into nonnegative charge. Its reasoning does not assume feasibility of earlier purchases.

3. **Offline comparison.** Monotonicity bounds the load at a feasible cap $R$ on any interval by the comparator's entering charge minus its leaving charge, hence by $B$. Each threshold is at most both $R$ and $D$. The harmonic denominator comparison gives the required target bound. The other two purchase floors are also bounded by both $R$ and $D$ because the comparator has the same discharge limit and nonnegative purchases. This proves the per-purchase guarantee against every admissible comparator.

**Scope.** The explicit cap $u_i$ bounds usable energy added per slot. The finite discharge limit bounds $d_i-q_i$. A bound on gross charge input equal to the current empty space depends on the state and falls outside this class. The theorem also leaves out charge decay, arbitrary terminal requirements and tariffs on total purchases. It makes no running-time claim for arbitrary real conversion laws.

## Reconstruction of the two failures

I independently solved the interval equations with exact fractions from the demands, capacities and efficiencies. For each interval I assigned demands to the two sides of the threshold, used weights $1$ above it and $r$ below it, and retained the consistent solution $u=(\sum_j w_jd_j-B)/\sum_j w_j$. I checked the upper and lower areas at this value and simulated purchases from the two modified rules. The following calculations allow the traces to be checked without running a script.

### Capacity on gross input, rules 2.a and 2.b

Take $B=245$, $r=1/10$ and demands $(2700,5,2700,265,2674,2700)$. On a surplus the stored increment is $r\min(B-b_i,T_i-d_i)$. On a deficit the withdrawal is $\min(b_i,d_i-T_i)$. At common request 2455 the cumulative withdrawals through the first five slots, including the initial zero, are $(0,245,0,245,26,245)$. Differences show that every subinterval through slot five has load at most 245. The first singleton attains 245. Thus rule 2.a uses average 2455 throughout these slots. Rule 2.b has no restart. Both denominators equal $H_6=49/20$.

| Slot | Average for 2.b | Target for 2.a | Target for 2.b | Purchase by both | Charge after slot |
|---:|---:|---:|---:|---:|---:|
| 1 | 2455 | 2600 | 2600 | 2600 | 145 |
| 2 | $24555/11$ | 2600 | $27600/11$ | 105 | 155 |
| 3 | 2455 | 2600 | 2600 | 2600 | 55 |
| 4 | $25910/11$ | 2600 | $1379500/539$ | 455 | 74 |
| 5 | 2455 | 2600 | 2600 | 2600 | 0 |
| 6 | $7540/3$ | $129590/49$ | $55100/21$ | 2700 | 0 |

The two low demands allow gross inputs 100 and 190, adding 10 and 19 usable units. The fifth slot consumes the remaining 74. For completeness the last average for 2.a is $5129/2$, attained on slots 5–6. At that request the cumulative withdrawals for prefix lengths 0–6 are $0,135.5,-120.45,15.05,-214.9,-105.4,30.1$, so the largest forward difference is 245. Only the empty battery and a target at most $D$ are needed for the final corrected purchase.

The comparator purchases $(2650,5,2650,265,2650,2650)$ give levels $(245,195,195,145,145,121,71)$, including the initial level. It never charges, so it respects the same input restriction. Its saving is 50.

### Strictly earlier full start, rule 2.b

Take $B=2$, $r=1/2$ and demands $(1,8,8)$. Capacity now limits stored energy after conversion. Count the initial start by default and allow a full start to enter the reset history only on the following slot. The selected starts are $(1,1,2)$.

- The first average is $-1$, giving target $34/11$. With no free space the purchase is 1 and the battery remains full.
- On slots 1–2 the equation $8-u=2+(u-1)/2$ gives $u=13/3$. With $H_3=11/6$ the second target is 6. Buying 6 empties the battery.
- On slots 2–3 the average is 7. With $H_2=3/2$ the last target is $22/3$. The correction raises it to 8.

The comparator buys $(1,7,7)$ and has levels $(2,2,1,0)$, saving one. Including the current full start would instead make the second target $20/3$, reserving $2/3$ for the final slot. The example concerns rule 2.b alone.

### Correspondence with Lean

[The alternatives](lean/BVariants.lean) implement the gross cap and the delayed index update separately. [The target checks](lean/BVariantBounds.lean) and [trace induction](lean/BVariantTrace.lean) connect the finite rows in [`Shaving.alternative_failures`](lean/BFailures.lean) to those recursions. All actual purchases are positive in both traces, so the zero floor has no effect. The comparator inequalities and exact updates witness feasibility without needing an optimality claim. In each example the last purchase equals $D$ and no earlier one exceeds $D$. The online saving is zero while the comparator saving is positive, so every finite multiplicative guarantee fails for the specified alternative. Neither example changes the conclusion for the original stored-energy convention with current full starts.
