# The first integer sample at intermediate sizes

Let $n\ge144$, $H=\lfloor7\sqrt n/20\rfloor$ and $\theta=(H+1)\pi/n$. The two estimates needed to join the exterior and middle root arguments at this sample are

$$
n\sin^2\theta>\frac65,\qquad
\frac{459}{40}\left(\frac{H}{H+1}\right)^n<\exp\left(-\frac{\pi}{\tan\theta}\right).
$$

They hold throughout the intermediate size range $251\le n<10000$. The second inequality places an exterior root before the sample whenever its modulus satisfies the upper bound on the left. Constructing the exterior roots and proving the successor signs in this range are separate proof obligations. [Original interlacing problem](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjLongCycleExcedances) · [Written intermediate argument](../../intermediate/README.md)

## Proof

Put $z=\sqrt n$. The floor bounds give $7z/20<H+1\le13z/30$ since $z\ge12$. Consequently $0<\theta<1/8$ and $z\theta>7\pi/20$. The Taylor inequality $\sin\theta>\theta-\theta^3/6$ gives $z\sin\theta>(383/384)(7/20)\pi>137/125$. Squaring yields the first estimate.

For the second estimate, the midpoint bound $\log(1+1/H)\ge1/(H+1/2)$ gives

$$
n\log(1+1/H)-\frac{n}{H+1}
\ge \frac{n}{2(H+1/2)(H+1)}
\ge \frac{450}{169}
>\frac52>\log(459/40).
$$

Since $\tan\theta>\theta$, we have $\pi/\tan\theta<n/(H+1)$. Exponentiating the previous inequality completes the proof.

An independent agent checked both inequalities using $\log(1-x)\le-x-x^2/2$ at $x=1/(H+1)$ for the second bound. The first six exponential-series terms at $5/2$ sum to $8963/768>459/40$. The reviewer confirmed that geometric separation alone leaves the signed root witnesses to be proved.

## Lean verification

On December 2, 2026 the two declarations `intermediate_integer_seam_geometry` and `intermediate_cap_before_integer_seam` compiled with warnings treated as errors. Their transitive axiom reports contain `propext`, `Classical.choice` and `Quot.sound`. The bundled `leanchecker` replay passed on the native arm64 build of Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. [Checked declarations](IntermediateIntegerSeam.lean) · [Earlier large-size sample](ExteriorIntegerSeam.lean)

Run from the repository root with that Lean release on the path. Set `MATHLIB_PROJECT` to a prepared Lake project with the stated mathlib revision and its compiled dependencies, or to that mathlib checkout after running `lake exe cache get` there.

~~~sh
topic="$(pwd)/topics/long-cycle-excedances/lean"
build_dir="$(mktemp -d)"
imports="$(cd "$MATHLIB_PROJECT" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$build_dir:$imports"
cd "$build_dir"
cp "$topic/front-middle-join/FrontModulusJoin.lean" "$topic/front-middle-join/JoinAngle.lean" .
cp "$topic/all-aspect-exterior/ExteriorIntegerSeam.lean" "$topic/all-aspect-exterior/IntermediateIntegerSeam.lean" .
for mod in FrontModulusJoin JoinAngle ExteriorIntegerSeam; do
  lean -o "$mod.olean" "$mod.lean" || exit 1
done
lean -DwarningAsError=true -o IntermediateIntegerSeam.olean IntermediateIntegerSeam.lean &&
  leanchecker --verbose IntermediateIntegerSeam
~~~
