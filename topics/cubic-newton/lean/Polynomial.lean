import NewtonClaim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The polynomial, its Taylor identities, and global control of the Hessian. -/
noncomputable section
namespace CubicStep

def F (z : Vec) : ℝ :=
  -z.1 / 1000 - 499 * z.1^2 / 2000 +
    (-3 * (z.1^3 - 3 * z.1 * z.2^2) + 4 * (3 * z.1^2 * z.2 - z.2^3)) / 30

def A (z : Vec) : Sym :=
  ((-3 * z.1 + 4 * z.2) / 5, (4 * z.1 + 3 * z.2) / 5, (3 * z.1 - 4 * z.2) / 5)

def G (z : Vec) : Vec :=
  (-1/1000 - 499 * z.1 / 1000 + (act (A z) z).1 / 2, (act (A z) z).2 / 2)

def H (z : Vec) : Sym :=
  ((A z).1 - 499/1000, (A z).2.1, (A z).2.2)

theorem nonneg (z : Vec) : 0 ≤ normSq z :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem cauchy (u v : Vec) : dot u v ^ 2 ≤ normSq u * normSq v := by
  unfold dot normSq
  nlinarith only [sq_nonneg (u.1 * v.2 - u.2 * v.1)]

theorem similarity (x v : Vec) : normSq (act (A x) v) = normSq x * normSq v := by
  simp only [normSq, act, A]
  ring

theorem lipschitz : HessianLipschitz H := by
  intro x y v
  have h : act (H x) v - act (H y) v = act (A (x - y)) v := by
    apply Prod.ext <;> simp only [act, H, A, Prod.fst_sub, Prod.snd_sub] <;> ring
  rw [h, similarity]

theorem linearError (x h : Vec) :
    F (x+h) - F x - dot (G x) h =
      dot h (act (H x) h) / 2 + dot h (act (A h) h) / 6 := by
  simp only [F, G, dot, act, H, A, Prod.fst_add, Prod.snd_add]
  ring

theorem gradientError (x h : Vec) :
    normSq (G (x+h) - G x - act (H x) h) = normSq h ^ 2 / 4 := by
  rw [sq (normSq h), ← similarity]
  have eq : G (x+h) - G x - act (H x) h =
      ((act (A h) h).1 / 2, (act (A h) h).2 / 2) := by
    apply Prod.ext <;> simp only [act, G, H, A, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add] <;> ring
  rw [eq]
  simp only [normSq]
  ring

end CubicStep
end
