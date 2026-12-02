# Lower-size aspect-thirteen contour

This development targets the original permutation rows at sizes $n,n+1$
with the same cutoff $k$, for $251\le n<1000$ and $13k\le n<20k$.
The old quotient would have degree $n-2$ and the complete nonzero root
lists would strictly interlace. There are 12,615 pairs in the slab.
Nine cutoff-thirteen pairs already have an end-to-end Lean check.

The current endpoint is conditional on the continuous real-part contour
budget and the exterior witnesses. The enclosed minor poles use five
possible positive labels. A separate rational certificate checks 275
nonempty and 23 empty boxes with 648 pointwise bounds. The largest old
error is at most $344511/10^6$ and the largest joint squared error is at
most $988626/10^6$. The direct join uses the same four-fifths sample as
the checked [lower-size aspect-twenty proof](../aspect-20/middle/two-circles/README.md).

Reproduce the rational residue checker and build this component closure
from the repository root with Lean 4.33.1 on the path.

```sh
python3 -B topics/long-cycle-excedances/lower-aspect-13/check_minor.py
python3 -Bu topics/long-cycle-excedances/lower-aspect-13/check.py /tmp/omr-lower-aspect13
```
