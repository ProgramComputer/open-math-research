import HardDraw

/-! Average the obstruction over the mechanism, then over the same fixed
family of test profiles for every possible deterministic draw. -/
noncomputable section
namespace TwoFacility.Lower.Geometry
open Finset
variable {X : Type} {a b : ℕ} (L : Geometry X)
variable {ε : ℝ} {z : X}

theorem combine_bound (ha : 0 < a) (hb : 0 < b) (A : StarData L z ε)
    {r : ℝ} (H : (L.game a b).Achieves r) :
    penalty a b ≤ ((a:ℝ)^2 + (b:ℝ)^2) * (r * (1 + 2 * ε)) := by
  obtain ⟨J,s,w,m,hw,h1,hbnd⟩ := H
  have lo : penalty a b ≤ ∑ j ∈ s, w j * L.combined z (m j) := by
    calc
      _ = ∑ j ∈ s, w j * penalty a b := by rw [← sum_mul,h1,one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        rcases (hw j hj).1.eq_or_lt with h|h
        · rw [← h, zero_mul, zero_mul]
        exact mul_le_mul_of_nonneg_left
          (L.hard_draw A _ (hw j hj).2
            (L.forced ha hb s w m r (fun j' hj' => (hw j' hj').1) hbnd hj h)) h.le
  let cost := fun (x : Voters a b → X) j => (L.game a b).social x (m j x)
  have hsum {t : ℕ} (P : Fin t → Voters a b → X) (o : O)
      (he : ∀ i, (L.game a b).social (P i) o = 1 + 2 * ε) :
      (∑ j ∈ s, w j * ((t:ℝ) * ∑ i, cost (P i) j)) ≤ (t:ℝ)^2 * (r * (1 + 2*ε)) := by
    calc
      _ = (t:ℝ) * ∑ i, ∑ j ∈ s, w j * cost (P i) j := by
        rw [sum_comm (s := univ) (t := s), mul_sum]
        apply sum_congr rfl
        intro j _
        rw [mul_left_comm, mul_sum]
      _ ≤ (t:ℝ) * ∑ _i : Fin t, r * (1 + 2 * ε) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg t)
        apply sum_le_sum
        intro i _
        exact (hbnd _ o).trans_eq (by rw [he])
      _ = _ := by simp [sq, mul_assoc]
  have hl := hsum (L.left z b) (⟨(2,0),by decide⟩ : O) (by
    intro i
    unfold left
    rw [split]
    exact L.test_cmp A i b)
  have hr := hsum (L.right z a) (⟨(0,2),by decide⟩ : O) (by
    intro i
    unfold right
    rw [split,add_comm]
    exact L.test_cmp A i a)
  unfold combined at lo
  simp only [mul_add, sum_add_distrib] at lo
  rw [add_mul]
  exact lo.trans (add_le_add hl hr)

end TwoFacility.Lower.Geometry
end
