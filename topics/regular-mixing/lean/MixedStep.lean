import Periods

noncomputable section
namespace Mixing
open Finset

variable {a b u z x : ℝ}

def phi (a b : ℝ) (L : ℕ) := (1-b^L)/(1-a*b^L)
def potential (a z : ℝ) := a/(2*(1-a))*(1-z)^2

lemma pos_mu (ha : a ≤ 0) (hu : 0 ≤ u) : 0 < 1-a*u := by
  linarith [mul_nonpos_of_nonpos_of_nonneg ha hu]

lemma phi_return (ha : a ≤ 0) (hb : 0 ≤ b) (L : ℕ) :
    phi a b L = 1-b^L*(1-a*phi a b L) := by
  have h := div_mul_cancel₀ (1-b^L) (pos_mu ha (pow_nonneg hb L)).ne'
  unfold phi
  linarith

lemma phi_le (ha : a ≤ 0) (hb : 0 ≤ b) (L : ℕ) : phi a b L ≤ 1 := by
  have hp := pow_nonneg hb L
  unfold phi
  rw [div_le_iff₀ (pos_mu ha hp)]
  linarith [mul_nonpos_of_nonpos_of_nonneg ha hp]

lemma mixed_range (ha : |a| < 1) (ha' : a ≤ 0) (hb : |b| < 1) (hb' : 0 ≤ b)
    (w : Policy) (n : ℕ) : a ≤ run a b 0 w n ∧ run a b 0 w n ≤ 1 := by
  have e : a*a ≤ 1 := by nlinarith [(abs_lt.mp ha).1]
  induction n with
  | zero => exact ⟨ha', zero_le_one⟩
  | succ n ih =>
    rw [run]
    cases w n
    · simp only [step, Bool.false_eq_true, ite_false]
      have hb1 := (abs_lt.mp hb).2
      constructor
      · linarith [ih.1, mul_nonneg (sub_nonneg.mpr hb1.le) (sub_nonneg.mpr ih.2)]
      · linarith [mul_le_mul_of_nonneg_left ih.2 hb']
    · simp only [step, ite_true]
      constructor
      · linarith [mul_le_mul_of_nonpos_left ih.2 ha']
      · exact (mul_le_mul_of_nonpos_left ih.1 ha').trans e

/-- The correction has a fixed sign. Its two square terms telescope
even when two consecutive gaps have different lengths. -/
lemma mixed_step (ha : |a| < 1) (ha' : a ≤ 0) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hz : a ≤ z) (hx : x = 1-u*(1-a*z)) :
    x-(1-u)/(1-a*u) ≤ potential a x - potential a z := by
  have pa : 0 < 1-a := by linarith
  have qa : 0 < 1-a*a := by nlinarith [(abs_lt.mp ha).1]
  have pz : 0 < 1-a*z := by linarith [mul_le_mul_of_nonpos_left hz ha']
  have prod : 0 < (1-a*z)*(1-a*u) := mul_pos pz (pos_mu ha' hu)
  have xz : a*z ≤ x := by
    linarith [mul_le_of_le_one_left pz.le hu']
  have hs : a*(1+a) ≤ z+x := by
    linarith [mul_le_mul_of_nonneg_right hz (show 0 ≤ 1+a by linarith [(abs_lt.mp ha).1])]
  have hp : 0 ≤ 1+a-a*(x+z) := by
    linarith [mul_nonneg (show 0 ≤ 1+a by linarith [(abs_lt.mp ha).1]) qa.le,
      mul_le_mul_of_nonpos_left hs ha']
  have eq :
      (x-(1-u)/(1-a*u) - (potential a x - potential a z))*((1-a*z)*(1-a*u)) =
      a/(2*(1-a))*(z-x)^2*(1+a-a*(x+z)) := by
    have hh := pos_mu ha' hu
    rw [mul_comm (1-a*z), ← mul_assoc, sub_mul (_ - _) _ (1-a*u),
      sub_mul x _ (1-a*u), div_mul_cancel₀ _ hh.ne']
    subst x
    unfold potential
    field_simp
    ring
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_left _ prod
  rw [eq]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg ha' (by linarith))
      (sq_nonneg _)) hp

end Mixing
end
