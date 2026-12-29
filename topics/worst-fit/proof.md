# The sharp ratio of Worst Fit

[Theorem 1 and full proof](paper.pdf#page=1) · [Source](paper.tex) · [Formal theorem](lean/Resolution.lean)

In the online maximum resource problem, opening an extra bin is a gain. It is legal only if the item fits none of the old bins. The two sides read the same list. Write $n$ for the number of Worst Fit bins and $m$ for the number of bins of any legal comparison packing. Our bound is $2m\le 3n$.

## Why a scale helps

If a comparison bin opens with size $x$, every preceding comparison load exceeds $1-x$. In either packing every pair of old bins has total load greater than one. Both observations use exact fits. These two strict inequalities let us charge openings against volume when $x\le1/3$ and use a more sensitive scale for the remaining items.

For $1/2<t<2/3$ define

$$
F_t(u)=\min\left(1,\max\left(0,\frac{u+t-1}{2t-1}\right)\right).
$$

A comparison bin earns $1+F_t(u)$. An old Worst Fit bin earns three above $t$, and $1+F_t(u)$ between $1-t$ and $t$. When an opener fits a bin in this middle range, the two gradual credits total at most one because $F_t(1-u)=1-F_t(u)$. This is the reason for centering the scale at $1/2$.

A bin below $1-t$ needs separate treatment. It is unique if it exists. The invariant allows at most one comparison bin below $t$ in this situation, and that exceptional load is at most the light Worst Fit load. The light bin counts one in the presence of this exception and zero otherwise. This leaves room to pay for an opener exactly when the opening rule could allow one.

## How the argument fits together

1. [Lemma 2](paper.pdf#page=2) separates prefixes whose Worst Fit bins can be set aside. Allowing the comparison to skip items sent to set-aside bins makes this precise.
2. [Lemma 3](paper.pdf#page=3) initializes the budget after the last comparison opening of size at most $1/3$. The proof pairs a light bin with one in the linear range, if possible. Otherwise integrality absorbs the deficit.
3. [Lemma 4](paper.pdf#page=4) follows both accounts through each item. At a drop in scale all earlier comparison bins have full credit. This permits the scale to adapt to the remaining openers.
4. [Lemma 5](paper.pdf#page=5) excludes the only possible one-unit shortfall by examining the final comparison opening. A positive margin in the scale makes the argument strict even if the corresponding Worst Fit insertion is an exact fit.

## Why no additive constant improves the ratio

Use the [Boyar et al. construction, Lemma 8, p. 11](https://imada.sdu.dk/~kslarsen/Papers/Resources/BEFKLPW06j/paper.pdf#page=11). In sixteenths of a bin, one block is $8,1,8,1,2,7,5$. After four items Worst Fit has loads $9,9$ and the comparator can have $10,8$. The next item gives $11,9$ against $10,10$. Thus seven opens a third comparison bin but fits exactly into the lighter Worst Fit bin. Five completes the other Worst Fit bin. It goes into the new comparison bin.

Each earlier block has left only full Worst Fit bins and comparison loads of at least ten. These cannot take the eights or the seven. The other items can always follow the same placements. Repeating $N$ times gives $3N$ against $2N$. For any $c<3/2$ and real $b$, choose a positive $N>b/(3-2c)$ to obtain $3N>2cN+b$.

The [verification record](verification.md) describes how the formal induction avoids a shortest-counterexample argument.
