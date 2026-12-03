# Independent review of the projection certificate

An independent agent reviewed the original determinant normalization, the Fourier-side analytic bounds and the exact partition of the mixed aspect-ten, eleven and twelve proof. The projection uses the same positive factor for the old row and the successor row. With $x=n\theta$ and centered coordinates $Y,Z$, the determinant has the sign of $\cos(x)Y-\sin(x)Z$. At the principal pair this expression is $\cos(x-\phi)$. Orthogonal projection bounds its adverse contribution by the Euclidean norm of the two centered errors. The scalar checker supplies a positive lower cosine and a strict squared-error comparison.

At the enlarged circle the bound $\log|1-z|+\mathrm{Re}(z)\le |z|^2/2$ follows by applying $\log v\le v-1$ to $v=|1-z|^2$. Abel summation at the conjugate reference pole bounds the harmonic prefix by $r/(2\pi)$, because the partial unit-circle geometric sums are bounded by $r/\pi$ and the first weight is $1/2$. The remaining signed lattice uses the checked coefficient envelope. I independently recomputed the finite radial harmonic loss for cutoffs 77 through 133 and obtained the upper bound $9097442/10^6\lt 183/20$.

The new [independent rational replay](review.py) traverses every leaf of the tree, reconstructs its bounds from the parent splits, and checks each inequality. The amplitude check uses the previously audited coefficient vector and independently evaluates its radial weights, logarithmic loss and prefactor. The replay independently constructs the four minor residue bounds, the gamma phase cap and the Taylor exponential bound. It also reproduces four strictly positive occupation margins using the [separate dyadic arithmetic](../marked-regular-cutoff/review_occupancy.py) supplied in the research package for issue #4. The three reused slabs regenerate byte-for-byte from the corresponding checked occupation sources.

| Aspect | Old size and cutoff pairs | Leaves | Least Fourier slack in millionths |
| --- | ---: | ---: | ---: |
| 10 | 915 | 147 | 9,581 |
| 11 | 3,234 | 378 | 5,627 |
| 12 | 5,705 | 431 | 3,840 |

These counts use the stated half-open aspect intervals. Thirty-four lower-boundary pairs were already covered by adjacent closed adaptive occupation slabs. The four independent occupation margin floors, in millionths, are 3,493 for slab 182, 39,872 for slab 183, 7,268 for slab 185 and 8,884 for the aspect-ten slab.

Run the following command from the repository root.

```sh
python3 -B topics/long-cycle-excedances/sine-projection/review.py
```

Use `--trees` to replay existing tree files or `--occupation-review` to supply a separately retained implementation of the dyadic arithmetic. This review checked the mathematical bounds and their exact arithmetic. The separately pinned Lean build checks the literal determinant and root-list transfer.
