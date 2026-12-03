# Lower-size aspect-thirteen contour

The theorem treats the original permutation rows at sizes $n,n+1$
with the same cutoff $k$, for $251\le n\lt1000$ and $13k\le n\lt20k$.
The old quotient has degree $n-2$ and the complete nonzero root
lists strictly interlace. The original rows weakly interlace. There are 12,615 pairs in the slab.
Nine cutoff-thirteen pairs already have an end-to-end Lean check. An independent agent
review checked the exact permutation rows, cutoff convention and quotient
degree. [Scope review](https://github.com/ProgramComputer/open-math-research/pull/421#issuecomment-7364175020)

**Formal verification.** 🟩 Full · Lean 4.33.1. [Original theorem](OriginalLowerAspect13Interlacing.lean) · [Pinned build and replay](verification.md)

The real
part of the contour logarithm couples the checked coefficient bounds
to the normalized original boundary integrals. The enclosed minor poles use five
possible positive labels. A separate rational certificate checks 275
nonempty and 23 empty boxes with 648 pointwise bounds. The largest old
error is at most $344511/10^6$ and the largest joint squared error is at
most $988626/10^6$. The amplitude checker covers 492 boxes with logarithmic bound
at most $-1628149/10^6$. The direct join uses the same four-fifths sample as
the checked [lower-size aspect-twenty proof](../aspect-20/middle/two-circles/README.md).

Reproduce both rational checkers and build the original endpoint
from the repository root with Lean 4.33.1 on the path.

```sh
python3 -B topics/long-cycle-excedances/lower-aspect-13/check_minor.py
python3 -B topics/long-cycle-excedances/lower-aspect-13/generate_amplitude.py
python3 -Bu topics/long-cycle-excedances/lower-aspect-13/check.py /tmp/omr-lower-aspect13 --complete
```
