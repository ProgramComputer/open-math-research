import AverageClaim
import Counting

noncomputable section
namespace AverageControl
open Finset IndependentRegular

variable {P : Kernel} {p : ℝ}

lemma law_unit (hP : Stochastic P) (hp : 0 ≤ p) (hp' : p ≤ 1) (v : Schedule) (n : ℕ) :
    0 ≤ law P v p n ∧ law P v p n ≤ 1 := by
  induction n with
  | zero => exact ⟨hp, hp'⟩
  | succ n ih =>
    have h (i : Bool) : P (v n) i true ≤ 1 := by linarith [hP.2 (v n) i, hP.1 (v n) i false]
    have q := sub_nonneg.mpr ih.2
    rw [law]
    dsimp only
    exact ⟨add_nonneg (mul_nonneg ih.1 (hP.1 _ _ _)) (mul_nonneg q (hP.1 _ _ _)),
      by linarith [mul_le_of_le_one_right ih.1 (h true), mul_le_of_le_one_right q (h false)]⟩

lemma floor_total (hP : Stochastic P) (r : Rewards) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ y : ℝ, ∀ (v : Schedule) (n : ℕ), n*y ≤ total P r v p n := by
  let y := min (min (r true true) (r true false)) (min (r false true) (r false false))
  have hu (a i : Bool) : y ≤ r a i := by
    unfold y
    cases a <;> cases i <;> simp
  refine ⟨y, fun v n => ?_⟩
  have h (i : ℕ) : y ≤ law P v p i*r (v i) true + (1-law P v p i)*r (v i) false := by
    have e := law_unit hP hp hp' v i
    linarith [mul_le_mul_of_nonneg_left (hu (v i) true) e.1,
      mul_le_mul_of_nonneg_left (hu (v i) false) (sub_nonneg.mpr e.2)]
  unfold total
  simpa using (sum_le_sum (s := range n) (fun i _ => h i))

end AverageControl
end
