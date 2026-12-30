import MixedStep
import Mathlib.Data.Finset.Max

noncomputable section
namespace Mixing
open Finset

variable {a b A B l g : ℝ}

def rate (a b A B l : ℝ) (L : ℕ) :=
  (A+l*phi a b L + (L : ℝ)*B) / ((L : ℝ)+1)

lemma mixed_best (ha : a ≤ 0) (hb : 0 ≤ b) (hl : 0 ≤ l) :
    ∃ g, B ≤ g ∧ (∀ L, rate a b A B l L ≤ g) ∧
      (g = B ∨ ∃ L, rate a b A B l L = g) := by
  by_cases h : ∀ L, rate a b A B l L ≤ B
  · exact ⟨B, le_rfl, h, Or.inl rfl⟩
  push Not at h
  obtain ⟨j, hj⟩ := h
  let r := rate a b A B l j
  have hp : 0 < r-B := sub_pos.mpr hj
  obtain ⟨K, hk⟩ := exists_nat_gt ((A+l-r)/(r-B))
  let S := insert j (range K)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image S (rate a b A B l) ⟨j, mem_insert_self _ _⟩
  have hmax : r ≤ rate a b A B l i := hi j (mem_insert_self _ _)
  refine ⟨rate a b A B l i, hj.le.trans hmax, ?_, Or.inr ⟨i, rfl⟩⟩
  intro L
  by_cases hL : L < K
  · exact hi L (mem_insert_of_mem (mem_range.mpr hL))
  · have hK : (K : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_not_gt hL
    refine le_trans ?_ hmax
    unfold rate
    apply (div_le_iff₀ (show 0 < (L : ℝ)+1 by positivity)).mpr
    linarith [(div_lt_iff₀ hp).mp hk, mul_le_mul_of_nonneg_right hK hp.le,
      mul_le_mul_of_nonneg_left (phi_le ha hb L) hl]

lemma mixed_bound (ha : |a| < 1) (ha' : a ≤ 0) (hb : |b| < 1) (hb' : 0 ≤ b)
    (hl : 0 ≤ l) (hB : B ≤ g) (hg : ∀ L, rate a b A B l L ≤ g)
    (w : Policy) (n : ℕ) : money a b A B l 0 w n ≤ n*g + (-l*potential a 0) := by
  have h : ∃ (z : ℝ) (L : ℕ), a ≤ z ∧ run a b 0 w n = 1-b^L*(1-a*z) ∧
      money a b A B l 0 w n ≤ n*g + (L : ℝ)*(B-g) + l*(potential a z - potential a 0) := by
    induction n with
    | zero => exact ⟨0, 0, ha', by simp [run], by simp [money]⟩
    | succ n ih =>
      obtain ⟨z, L, hz, hx, hh⟩ := ih
      rw [run, money, Nat.cast_succ]
      cases hw : w n
      · refine ⟨z, L+1, hz, ?_, ?_⟩
        · simp only [step, Bool.false_eq_true, ite_false, pow_succ, hx]
          ring
        · simp only [fee, Bool.false_eq_true, ite_false, Nat.cast_succ]
          linarith
      · refine ⟨run a b 0 w n, 0, (mixed_range ha ha' hb hb' w n).1, ?_, ?_⟩
        · simp [step]
        · simp only [fee, ite_true, Nat.cast_zero]
          have h1 := mixed_step ha ha' (pow_nonneg hb' L)
            (pow_le_one₀ hb' (abs_lt.mp hb).2.le) hz hx
          have h2 := (div_le_iff₀ (show 0 < (L : ℝ)+1 by positivity)).mp (hg L)
          unfold phi at h2
          linarith [mul_le_mul_of_nonneg_left h1 hl]
  obtain ⟨z, L, _, _, he⟩ := h
  have hp : potential a z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg ha' (by linarith)) (sq_nonneg _)
  linarith [mul_nonpos_of_nonneg_of_nonpos hl hp,
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) L) (sub_nonpos.mpr hB)]

lemma mixed_wins (ha : |a| < 1) (ha' : a ≤ 0) (hb : |b| < 1) (hb' : 0 ≤ b)
    (hl : 0 ≤ l) : Wins (money a b A B l 0) SimpleWord := by
  obtain ⟨g, hB, hg, hm⟩ := mixed_best (A:=A) (B:=B) ha' hb' hl
  have hu := mixed_bound ha ha' hb hb' hl hB hg
  rcases hm with h | ⟨L, hL⟩
  · subst g
    exact wins_of_sandwich (simple_pure false) (B := 0) (by simp [money_false]) hu
  · apply periodic_wins ha hb (phi_return ha' hb' L) _ hu
    rw [mul_comm ((L : ℝ)+1)]
    exact (div_eq_iff (show (L : ℝ)+1 ≠ 0 by positivity)).mp hL

end Mixing
end
