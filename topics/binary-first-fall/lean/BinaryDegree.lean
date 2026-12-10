import Powers
import Mathlib.Algebra.Algebra.Bilinear

open scoped BigOperators

namespace Semaev

variable {ι K : Type*} [Fintype ι] [Field K]

theorem lin_coordinate [DecidableEq ι] (i : ι) (x : ι → ZMod 2) :
    lin (Pi.single i (1 : K)) x = if x i = 0 then 0 else 1 := by
  unfold lin
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

variable [Algebra (ZMod 2) K]

/-- A binary-linear projection of field values does not raise Boolean degree. -/
theorem LeDeg.projectBinary {d : ℕ} {f : (ι → ZMod 2) → K}
    (hf : LeDeg d f) (L : K →ₗ[ZMod 2] ZMod 2) :
    LeDeg d (fun x => L (f x)) := by
  classical
  induction hf generalizing L with
  | const d c => exact LeDeg.const d (L c)
  | @add d f g _ _ ihf ihg =>
    have h : (fun x => L ((f + g) x)) =
        (fun x => L (f x)) + (fun x => L (g x)) := by
      funext x
      exact map_add L (f x) (g x)
    rw [h]
    exact (ihf L).add (ihg L)
  | @smul d f c _ ih =>
    exact ih (L.comp (LinearMap.mulLeft (ZMod 2) c))
  | @lin_mul d f u _ ih =>
    let term (i : ι) : (ι → ZMod 2) → ZMod 2 :=
      Semaev.lin (Pi.single i 1) * fun x => L (u i * f x)
    have hterms : LeDeg (d + 1) (∑ i, term i) := by
      apply LeDeg.sum
      intro i _
      exact (ih (L.comp (LinearMap.mulLeft (ZMod 2) (u i)))).lin_mul (Pi.single i 1)
    convert hterms using 1
    funext x
    simp only [Finset.sum_apply, term, Pi.mul_apply, lin_coordinate]
    change L ((∑ i, u i * (if x i = 0 then 0 else 1)) * f x) = _
    rw [Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp

/-- Embedding binary values in the coefficient field preserves Boolean degree. -/
theorem LeDeg.liftBinary {d : ℕ} {f : (ι → ZMod 2) → ZMod 2} (hf : LeDeg d f) :
    LeDeg d (fun x => algebraMap (ZMod 2) K (f x)) :=
  hf.mapRingHom (algebraMap (ZMod 2) K)

end Semaev
