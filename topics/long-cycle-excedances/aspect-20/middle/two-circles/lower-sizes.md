# Aspect-twenty interlacing at old sizes 251 through 999

The [proposed Lean endpoint](OriginalSmallTwoCircleInterlacing.lean) compares the
literal original rows at sizes $n$ and $n+1$ for $251\le n<1000$, $8\le k$,
and $20k\le n$. It states strict negative interlacing after division by the
common zero and weak real interlacing for the undivided rows. This range
contains 17,805 size–cutoff pairs. The full endpoint replay is pending.

## Two-circle estimates

The same 5,928 amplitude rectangles pass with 251 as the lower size. The
radius choices, endpoint coefficient vectors and cutoff groups are the same
as in the larger-size certificate. The [rational comparison](check_rational.py)
has a worst upper logarithmic bound of about $-5.0149823$ on the widened range.
The [minor-residue checker](../minor-residues/check_boxes.py) uses
$\log(1+u)\ge2u/(2+u)$. Its widened split tree checks 1,590 pole inequalities.

## The four-fifths phase sample

Put $z=\sqrt n$, $H=\lfloor7z/20\rfloor$, $a=H+4/5$,
$\theta=a\pi/n$ and $s=\pi/\tan\theta$. The floor bounds give

$$
\frac{337}{1000}z<a\le\frac{401}{1000}z,
\qquad H+\frac12\le\frac{191}{500}z.
$$

Since $z\ge79/5$, the angle is less than $2/25$. The elementary sine and cosine
bounds give $n\sin^2\theta>1$ and $s>(12/5)z\ge10\sqrt{k}$. The bound
$|\Im G_s(s+i\pi)|<12/25$ then puts the old phase below $(H+1)\pi$, because
$2/25+12/25<\pi/5$. [Geometry and phase inequalities](SmallWideJoinAngle.lean)

The existing coefficient ratio bounds the right endpoint of the last
exterior window by $7(H/(H+1))^n$. The midpoint lower bound on
$\log(1+1/H)$ and the upper bound $s<n/a$ give the strict comparison

$$
\frac{n}{H+1/2}-\frac{n}{H+4/5}>\frac{39}{20}>\log 7.
$$

The last actual old root is strictly inside that exterior window, hence its
modulus is strictly less than $e^{-s}$. The signed windows are separated, so
the generic before-sample theorem supplies the same strict comparison for
all $H$ ordered exterior roots before the middle cells are counted.
[Last-window comparison](SmallWidePhaseCap.lean) ·
[Actual signed exterior roots and interlacing](OriginalSmallTwoCircleInterlacing.lean)

The rational companion checks all 749 old sizes, including both sides of
the six increases of $H$ at 294, 400, 523, 662, 817 and 988. At 294, with
$H=6$, the smallest checked lower logarithmic gap is $441/221$.

```sh
topic=topics/long-cycle-excedances/aspect-20/middle/two-circles
python3 -B "$topic/check_small_seam.py"
python3 -B "$topic/check_rational.py"
python3 -B "$topic/../minor-residues/check_boxes.py"
python3 -Bu "$topic/check-original.py" /tmp/lean-original-small-wide
```
