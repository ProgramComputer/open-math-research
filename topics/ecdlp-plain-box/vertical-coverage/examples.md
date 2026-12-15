# Exact checks on five families

[Two enumerators](check.py) compute distinct affine targets for every shift, including singular shifts interpreted by the coordinate formula. The first uses the slope and input abscissas. For nonzero slope the sum and difference of the ordinates determine both inputs and hence the shift. For zero slope it takes every equal-ordinate pair with equal cubic values. The second enumerates the two square fibers directly at each shift.

The program compares the **sets** of output points. It checks the exception inequality at every jump of the counting function, which suffices since the right side increases in $T$. It also counts the distinct shifts and output abscissas of same-shift collisions for each two different eligible unordered pairs, using every possible input sign.

| $p$ | $A$ | Abscissas | Minimum targets | Maximum targets |
|---:|---:|---|---:|---:|
| 577 | 0 | $1,\ldots,24$ | 12 | 426 |
| 577 | 1 | $1,\ldots,24$ | 40 | 434 |
| 577 | 576 | $1,\ldots,24$ | 66 | 440 |
| 577 | 0 | Cube preimages below | 0 | 531 |
| 1009 | 2 | $i^2$ for $0\le i\le30$ | 82 | 667 |

These are 3,317 instances, counting the set as part of the input. The two methods agree in all cases. There are 103,161 choices of family and two eligible unordered pairs with at least one collision. [Machine-readable counts by shift](checks.json) have zero-based indexing. The constants make the large-threshold bounds weak in these small fields. The examples test the interpretation and the collision lemma, while the theorem follows from the [general proof](proof.md).

## Why three shifts are necessary

Take $p=577$, $A=0$ and $S=\lbrace 1,\ldots,24\rbrace$. The disjoint pairs $(8,17)$ and $(10,23)$ have unequal cubic values within each pair. Here are simultaneous witnesses. The two columns of input ordinates follow the order of the displayed abscissas.

| $b$ | Common output $z$ | Ordinates at $8,17$ | Ordinates at $10,23$ |
|---:|---:|---|---|
| 1 | 74 | 192, 426 | 247, 233 |
| 451 | 399 | 92, 177 | 126, 524 |
| 528 | 575 | 283, 367 | 124, 576 |

All three curves are nonsingular. Direct substitution verifies each row. Thus the maximum three in the same-shift abscissa lemma is attained. This does not establish optimality of the constants in the final inequality.

## Why one arbitrary set may miss a curve

The blind reviewer identified the set of all $x\in\mathbb F_{577}$ with $x^3\in\lbrace 1,3,8,9,11,14,19,20\rbrace$. It has size 24. At $b=218$ and $A=0$, every $x^3+b$ for these abscissas is a quadratic nonresidue. This exceptional nonsingular member has no inputs. It gives no counterexample for the prescribed interval.

## Reproduction

Run with Python 3.10 or later from this directory.

~~~sh
python3 -I check.py > /tmp/chord-checks.json
cmp checks.json /tmp/chord-checks.json
~~~
