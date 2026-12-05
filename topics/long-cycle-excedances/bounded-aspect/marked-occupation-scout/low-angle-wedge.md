# Signed first middle cells below cutoff 200

This exact scalar replay covers 129,234 pairs at $1000\le n\le3000$,
$k\lt200$ and $6k\le n\le15k$. It uses the integer middle sample from the
[original exterior theorem](../../lean/all-aspect-exterior/IntermediateOrderedExterior.lean).
The bounds are arithmetic inputs for a determinant proof. Lean checks
the signed comparison for the actual principal row, the two factored
companions, the signed bin calibration and the combination of the singleton
and multiple bin budgets. Instantiating the angular and radial inputs from
the scalar boxes and transferring the resulting budget to the determinant
remain open in Lean.

## Angle loads

Put $H=\lfloor7\sqrt n/20\rfloor$ and let $j\ge H+1$. Use one slab per
$H$, aspect intervals of width $1/4$, and cutoff bands
65–79, 80–99, 100–124, 125–149, 150–174 and 175–199. The aspect intervals
are half-open except at the last right endpoint. For a slab with smallest
and largest feasible sizes $N_0,N_1$, minimum feasible cutoff $K$ and
upper aspect $U$, put

$$
q=j(333/106)\left(1-\frac{(j(333/106)/N_0)^2}{6}\right).
$$

For $j\pi/n\le\theta\le\pi/2$ the cubic sine lower bound gives
$\sin\theta\ge q/n$. The checker uses the three rational loads

$$
k\sin\theta\ge q\max(K/N_1,1/U),
\qquad
k\sin^2\theta\ge\frac{q^2}{N_1}\max(K/N_1,1/U),
\qquad
n\sin^2\theta\ge\frac{q^2}{N_1}.
$$

The unsigned four-bin Euler envelope passes from rank $H+1$ on
110,848 pairs, from one rank later on 12,917, from two ranks later on
4,494, and from three ranks later on 975. The smallest rational margin
is $297660509/40000000000$. All sizes from 2360 in this domain pass
from rank $H+1$.

## The signed singleton charge

The remaining 24,830 cells use the same bounds on each whole cell
$[j\pi/n,(j+1)\pi/n]$. At the distinguished pole $a=1$, keep the
companion factors at $p=-1$ and $p=3$ as two separate factors $1+F_p$.
Use the Euler envelope only for the other factors. Conjugation gives
the same bound at the opposite distinguished pole.

Let $w_p=\cos\theta+ip\sin\theta$, $\rho_p=|w_p|^{-1}$ and
$\phi_p=\arg w_p$. For a singleton of degree $s$ at $p>1$, its real
centered coefficient is
$-b_s\rho_p^{s-1}\sin(\pi x)/(|p-1|\sin\theta)$ with
$x=((s-1)\phi_p-s\theta)/\pi$. For $p\lt0$, the same expression holds
with $x=((s-1)|\phi_p|+s\theta)/\pi$. In both cases the bounds

$$
|p|\theta-\frac{|p|^3\theta^3}{3}\le |\phi_p|\le |p|\theta
$$

give a rational interval for $x$. They follow from the arctangent
cubic lower bound and $\phi_p'=p/(\cos^2\theta+p^2\sin^2\theta)$.
The checker uses $333/106\lt\pi\lt355/113$.

For $p=-5,-3,-1,3,5$, the adverse singleton charge uses the positive
part of $\sin(\pi x)$ at $s=k$ and the positive part of $-\sin(\pi x)$
at $k\lt s\lt2k$. The jump at $s=2k$ retains its full absolute bound.
This adjusts only singleton contributions to bins four through eight.
Two factors can first appear in bin eight. Their unsigned coefficient
bound is preserved.

The signed singleton comparison and the two separately multiplied
factors are both used. The exploratory wholly unsigned product still
had a negative margin in this domain. The verified scalar replay uses
the ordinary $|a|$ bound on the nonprincipal value projection and
requires no fractional phase subdivisions.

### Lean check for an original principal coefficient

At lattice index $q\ne0$ the companion pole is $2q+1$. The declaration
`centered_principal_primitive_real` applies to the coefficient of the
repository's `occupiedPrimitive`, multiplied by the actual principal
phase factor. It uses the principal complex argument on either half of
the lattice. `centered_principal_primitive_loss_le` bounds the negative
real part using an upper bound on the appropriate signed sine at every
degree $k\le s\lt 2k$. It uses the literal numerator coefficients at the
cutoff and throughout the first regular block.
[Lean statements and proofs](../../lean/paired-profile/OccupationSignedPrimitive.lean)

`occupied_principal_coeff_below_twice` identifies the actual occupied
coefficient as the sum of singleton terms in this degree interval.
Each factor vanishes below the cutoff, so every product with at least
two selected companion poles starts at degree $2k$ or higher.
`occupied_principal_singleton_loss_le` sums the signed caps over the
complete finite pole set in the principal row.
[Lean coefficient comparison](../../lean/paired-profile/OccupationSignedProduct.lean)

`bin_two_separated_product_bounds` bounds both the full bin polynomial
and its part with at least two selected companions. For the ordinary
product $P$ with singleton polynomial $L$, and individually bounded
companion polynomials $U,V$, the exact multiple part is

$$
P(1+U)(1+V)-1-(L+U+V)=(P-1-L)+(U+V)(P-1)+UVP.
$$

The existing rounded recurrence bounds $P$ and $P-1-L$. Coefficientwise
multiplication then carries both bounds through the two retained factors.
[Lean product bounds](../../lean/sine-comparison/OccupationSeparatedFactors.lean)

`centered_principal_phase_bounds` proves the cubic phase enclosure for
both signs of the companion pole. `centered_principal_phase_reflected`
gives the exact linear phase at the pole of index $-1$.
`centered_principal_signed_sine_interval_le` converts a bound on each
intersecting sine period into the signed cap used by the singleton
coefficient. The normalized sine argument gains one unit of pi at the
regular degrees.
[Lean phase and interval bounds](../../lean/paired-profile/OccupationSignedPhase.lean)

`signed_principal_row_deficit_with_singletons` applies these per-degree
comparisons to the old row. The proof uses the literal cutoff weight
and its nonnegativity to sum the signed bounds. At degree $2k$ and later
it uses the ordinary occupied coefficient norm.
[Lean principal deficit](../../lean/paired-profile/OccupationSignedPrincipalLoss.lean)

`occupied_principal_signed_marked_comparison` separates the true signed
singleton terms from the absolute multiple terms at every positive
degree. `signed_principal_row_marked_deficit` sums the two through their
joint degree and bin support. With the rounded absolute linear bound
and the signed singleton bound in each bin, `weighted_signed_bin_budget`
cancels the same linear allowance once and applies the singleton discount
to the full coefficient envelope.
[Lean marked comparison and weighted budget](../../lean/paired-profile/OccupationSignedMarkedComparison.lean)

`primitive_regular_checker_bin_mass` bounds the ordinary mass after
removing the degree-$2k$ jump from bin eight.
`principal_singleton_first_bin_bound` gives the per-pole signed
comparison for bins four through eight. The proof multiplies the
ordinary envelope by the sine cap and retains the full jump allotment.
`principal_signed_bin_calibrated` sums over the companion poles and
subtracts this saving from any rounded upper bound for the unsigned
linear bin coefficient.
[Lean ordinary bin mass](../../lean/sine-comparison/PrimitiveCheckerMass.lean) ·
[Lean signed bin calibration](../../lean/paired-profile/OccupationSignedBinCalibration.lean)

An independent agent reviewed the signed primitive and phase sources
at `8de093991454acbf031fa49c3b7c6dd612de76e9`. The comparison matched the
pole gap, the two argument conventions, the numerator coefficient signs,
the exact reflected phase and the absolute charge at degree $2k$ with
the scalar checker.

Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib
`0df444a360eaa60ab8c11dca51a86af692955474` compiled and replayed the
primitive source at SHA-256
`8689448f197c5dd8ec9ca18e1276a1ce8b6985fb6e77f698615a0e9c3d7b846d`
the product source at SHA-256
`e99836e4b8316c68d776571d5910cbe04b43f43bf7ca1e55129be37b25c94008`,
the separated-product source at SHA-256
`379d045f8830f5672d6bf3f40f4208a867312b2ff3d2abc02fe195bbbafd340d`
the phase source at SHA-256
`8d4780731ecfb9b487e0c0075e4a368f1b0a62c016b4e90f02797929cad161f9`
the deficit source at SHA-256
`c8c6941f2e3475f51175a9cb3e2eeaf9ddfb126fd1ffd44a666271fb1a40869b`
the marked comparison source at SHA-256
`c99bafa56e4677c9a1012e52464d459bca2c903cbf0ca7090920d8cfe9df123d`
the ordinary bin mass source at SHA-256
`d15fdd28c8139f9be497043412d150ce41ef8e556a89fb10fa4e3bdfb9e77b67`
and the signed bin calibration source at SHA-256
`a83c4c4d943548475f51ee0e574e75d8db5cb726cac124d0b04a2b8d8ce8825a`.
The audited declarations use `propext`, `Classical.choice` and `Quot.sound`.
After staging the pinned paired-profile imports, copy the checked proof
files to the Lake project directory and run the module checks in order.
[Pinned paired-profile build](../../lean/paired-profile/check.py)

~~~sh
for module in PrimitiveCheckerMass OccupationSignedPrimitive OccupationSignedProduct OccupationSeparatedFactors OccupationSignedPhase OccupationSignedPrincipalLoss OccupationSignedMarkedComparison OccupationSignedBinCalibration
do
  lake env lean -DwarningAsError=true -o ".lake/build/lib/lean/$module.olean" "$module.lean"
  lake env leanchecker --verbose "$module"
done
~~~

All 24,830 cells pass in 114 signed boxes. Their smallest margin is
$9210320959/200000000000$. The [integer-phase transfer](https://github.com/ProgramComputer/open-math-research/pull/415)
describes how a determinant bound over these cells and the unsigned
upper interval supplies the full original root lists.

~~~sh
python3 -Bu topics/long-cycle-excedances/bounded-aspect/marked-occupation-scout/check_wedge.py
~~~
