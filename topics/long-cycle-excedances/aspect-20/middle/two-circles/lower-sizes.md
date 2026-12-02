# Aspect-twenty interlacing at old sizes 251 through 999

Lean 4.33.1 checks [the original interlacing theorem](OriginalSmallTwoCircleInterlacing.lean) for the
literal original rows at sizes $n$ and $n+1$ for $251\le n\lt 1000$, $8\le k$,
and $20k\le n$. It states strict negative interlacing after division by the
common zero and weak real interlacing for the undivided rows. This range
contains 17,805 size–cutoff pairs.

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
\frac{337}{1000}z\lt a\le\frac{401}{1000}z,
\qquad H+\frac12\le\frac{191}{500}z.
$$

Since $z\ge79/5$, the angle is less than $2/25$. The elementary sine and cosine
bounds give $n\sin^2\theta\gt 1$ and $s\gt (12/5)z\ge10\sqrt{k}$. The bound
$|\Im G_s(s+i\pi)|\lt 12/25$ then puts the old phase below $(H+1)\pi$, because
$2/25+12/25\lt \pi/5$. [Geometry and phase inequalities](SmallWideJoinAngle.lean)

The existing coefficient ratio bounds the right endpoint of the last
exterior window by $7(H/(H+1))^n$. The midpoint lower bound on
$\log(1+1/H)$ and the upper bound $s\lt n/a$ give the strict comparison

$$
\frac{n}{H+1/2}-\frac{n}{H+4/5}\gt \frac{39}{20}\gt \log 7.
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

## Verification

The [hosted replay](https://github.com/ProgramComputer/open-math-research/actions/runs/46974675422)
checked source commit `ac40c22e73d2ce12b8f8990e5cd6b0d752dd78f3` with Lean 4.33.1
at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474` and the supplying development
at `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`.

The initial stage compiled 319 repository modules, replayed ten, and
audited 25 declarations. The nested minor-residue arithmetic module
replayed separately. The driver regenerated 328 amplitude-ledger
modules and replayed their joined height cover. The last stage checked
the 322-module repository closure, replayed all three final modules
and audited five declarations. The actual ordered exterior roots and
`RepositoryQuotientAudit.original_small_intermediate_aspect20_interlacing`
both use only `propext`, `Classical.choice`, and `Quot.sound`. The endpoint
uses the original minimum-cycle enumerators at the same cutoff in both
rows, with old quotient degree `n-2`. I reran the exact seam check after
the hosted replay.
[Independent agent-assisted scope review](https://github.com/ProgramComputer/open-math-research/pull/409#pullrequestreview-6159088170)

The [archived log](https://github.com/ProgramComputer/open-math-research/actions/runs/46974675422/artifacts/15661095267)
has SHA-256 `f9f9495a2e35ae44e6c493968c8373c3cfa01edaef4cd3e83a1624f439e824ee`.
The archive digest is `9a12b4bd3ce20377b14eb64c41e5d92e2cc95089a36803d6673c36c557ec431c`.

```sh
topic=topics/long-cycle-excedances/aspect-20/middle/two-circles
python3 -B "$topic/check_small_seam.py"
python3 -B "$topic/check_rational.py"
python3 -B "$topic/../minor-residues/check_boxes.py"
python3 -Bu "$topic/check-original.py" /tmp/lean-original-small-wide
```
