# Exact three-slot comparison with charging losses

Run `python3 exact.py` in this directory with Python 3.10 or later. No packages are required.
The program checks ten cases with rational arithmetic. It prints both optimal factors and
one forcing profile for each. The word `floor` means that the defining lower bound of one
is attained.

## What recharging changes

Take a full battery of capacity $B=1$, a discharge limit of one, charging efficiency
$r=1/2$ and a limit of $U=1/2$ on usable energy added per slot. Demands $(x,y,z)$ range
independently over $[2,3]\times[1,5/4]\times[1,3]$. The middle slot offers a chance
to refill the battery before the last demand is known. Disabling charging sets $U=0$.

| Who can recharge | Optimal peak factor | Optimal reduction factor | Forcing profile for both |
|---|---:|---:|---|
| Online and offline | $70/53$ | $39/22$ | $(2,5/4,11/4)$ |
| Offline only | $11/8$ | $2$ | $(2,1,8/3)$ |
| Neither | $4/3$ | $2$ | $(2,1,3)$ |

The first two rows use the **same offline benchmark**. Against that benchmark, recharging
improves the optimal guaranteed share of the offline reduction from $1/2$ to $22/39$.
The middle row optimizes over all controllers that forgo charging. The last row changes
the benchmark too. Each objective has its own policy. These are model guarantees.

Here the realized purchase peak is $R$, the original demand peak is $D_3$ and the
minimum offline purchase peak is $V_3$. For a factor $p\ge 1$ we require
$R\le pV_3$ for peak minimization or $D_3-V_3\le p(D_3-R)$ for reduction.
The debit for a purchase $q$ against demand $d$ is $\max(d-q,r(d-q),-U)$.
Subtract it from the current charge and discard overflow above $B$.
A schedule is feasible if the charge never becomes negative, $q\ge 0$ and $d-q\le B$
at every step. These conventions follow the [model in #735](https://github.com/ProgramComputer/open-math-research/issues/735).

### Lower certificates

Let $D_i,V_i$ be the demand peak and minimum offline purchase peak when unseen demands
are set to their lower endpoints. For a factor $p$, causality bounds the purchase in
slot $i$ by $pV_i$ for the peak objective or $D_i-(D_i-V_i)/p$ for reduction.
These caps also suffice if feasible, since both completion values can only increase.

For the first profile $D=(2,2,11/4)$ and $V=(1,9/8,7/4)$. The first slot, the first two
slots together and the last slot give the respective lower bounds on $V_i$.
Each constant purchase $V_i$ works on its completion. In particular, at $7/4$ the battery
loses $1/4$, regains $1/4$ and finishes empty. Any online purchases $q$ must satisfy

$$
(x-q_1)+\tfrac12(y-q_2)+(z-q_3)\le 1.
$$

Substituting the two caps gives $35/8\le p(53/16)$ and $39/16\le p(11/8)$.
When the online controller cannot recharge, the middle debit is nonnegative.
We may then omit it from the lower bound. For the other
profiles $D=(2,2,z)$ and $V=(1,1,z-1)$, again attained by constant purchases.
This gives $p\ge (1+z)/z$ and $p\ge 2$.

### Upper certificates

Write $(A,W,H)=(V_1,V_2,V_3)$. Throughout the box $A=x-1$ and $W\ge (x+y-1)/2$.
The first slot forces a purchase of at least $x-1$. Buying that amount throughout
the first completion suffices.
The second bound follows from summing the first two debits. We have $H\ge 1$
and $H\ge z-1$. With offline recharging the displayed inequality applied to a constant
purchase also gives $H\ge (2x+y+2z-2)/5$.

For reduction write $s=1/p$. If the current demand is $d_i$, then $D_i\ge d_i$ and
$V_i\ge d_i-1$. Thus $q_i=(1-s)D_i+sV_i\ge d_i-s$.
Since $D_2=x$, the middle purchase satisfies

$$
q_2-y\ge (1-s/2)(x-y)-s/2.
$$

At $s=22/39$ this surplus is at least $10/39$ because $x-y\ge 3/4$.
The battery gains at least $5/39$ since both its charge limit and the space
freed by the first debit of $s$ exceed that amount.
Thus $2s-5/39=1$ suffices. Without online charging, $s=1/2$ works since the middle
debit is zero.

For the peak objective take the factor $p$ in each row. Then $q_2=pW>y$.
Every single debit is at most one since $q_i\ge V_i$. Only an interval containing
both end slots can still fail. If the last slot charges, there is nothing left to prove.
The first debit is positive since $p(x-1)<x$ on this box.
When the last slot also discharges, online charging requires both inequalities

$$
p(A+W/2+H)\ge x+y/2+z-1,\qquad p(A+H)\ge x+z-3/2.
$$

These account for the efficiency and the charge limit. In the second inequality
$A+H\ge\max(2,x+z-2)$, so it suffices to check $2p\ge 5/2$ at $x+z=4$.
In the first, use $W\ge(x+y-1)/2$ and $H\ge\max(z-1,(2x+y+2z-2)/5)$.
The resulting difference of left and right sides is smallest when
$z-1=(2x+y+2z-2)/5$, since its slopes in $z$ are $2p/5-1<0$ and $p-1>0$.
Substituting $z=(2x+y+3)/3$, even if outside the box, gives the lower bound

$$
\frac{550(x-2)+40(5/4-y)}{636}\ge 0.
$$

Without online charging we need $p(A+H)\ge x+z-1$. For the second row the same crossing
gives a difference of at least $(15x+3y-33)/24\ge 0$. For the third row we instead
use $H\ge\max(z-1,(x+z-1)/2)$. The crossing at $z=x+1$ gives $(2x-4)/3\ge 0$.

## How the exhaustive check works

The checker sets the discharge limit to $B$. For each interval it expands the three
debit branches to obtain all inequalities $a\cdot(d-q)\le C$. A constant purchase
must be at least $(a\cdot d-C)/\sum_i a_i$ for every nonzero $a$. The maximum of
these bounds and zero is feasible. Indeed, the empty space after each slot equals the
larger of zero and the previous empty space plus the debit. It is therefore the largest
sum of debits over suffixes ending there, including the empty suffix.
The interval inequalities bound all these sums by $B$. The script checks feasibility
directly by simulating the offline purchase on each completion at every vertex.

For each completion the checker forms all affine candidates for $D_i,V_i$.
If another form dominates a candidate at every corner, affinity lets us discard it.
Equal forms need only one representative. The remaining pairwise equality planes and box faces subdivide the box
into cells. Every cell vertex solves a full-rank subset of $T$ equations, even at ties
or with fixed coordinates. The script enumerates all such intersections inside the box.

For each online cut let $N=a\cdot d-C$, $Z=a\cdot V$ and $K=a\cdot D$.
The caps require $N\le pZ$ or $K-Z\le p(K-N)$. At each vertex the checker computes
the largest necessary factor, checking inequalities with zero denominator directly.
For fixed $p$ each inequality is affine on every cell, so the vertex maximum suffices
on the entire box. The script replays both policies through the clipped battery update
and checks both performance inequalities at every vertex. The first three rows
produce 167, 167 and 55 distinct vertices respectively.

This is a small-instance check. There are at most $\sum_{j=1}^T(T-j+1)3^j$ cuts
before pruning and $\binom{m}{T}$ systems for $m$ plane equations.
The other cases include renewable surplus, a fixed middle demand, zero capacity,
one slot and three lossless examples on $[1,4]^3$ with $U=B$.
On that positive box the peak factor reaches
three at $B=3$, and the reduction factor reaches three at $B=1$. At $B=5/2$ every
offline peak is at least $1/6$ by total balance and the exact peak factor is $9/4$.
