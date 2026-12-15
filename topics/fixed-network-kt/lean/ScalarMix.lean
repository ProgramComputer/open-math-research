import ScalarMatrix
import ScalarKT

/-! Scalar disagreement estimates for constant gossip. -/
namespace Gossip
noncomputable section
open scoped Matrix
variable {N : ℕ}

theorem stoch_mul {A B : Mat N} (ha : Stoch A) (hb : Stoch B) : Stoch (A * B) := by
  constructor
  · intro i j
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ha.entry i k) (hb.entry k j)
  · intro i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hb.row, mul_one, ha.row]
  · intro j
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ha.col, one_mul, hb.col]

theorem stoch_pow {W : Mat N} (hw : Stoch W) (k : ℕ) : Stoch (W^k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    constructor
    · intro i j
      rw [Matrix.one_apply]
      split <;> norm_num
    · intro i
      simp [Matrix.one_apply]
    · intro j
      simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ]
    exact stoch_mul ih hw

theorem avg_mulVec {M : Mat N} (hm : Stoch M) (c : Vec N) : avg (M *ᵥ c) = avg c := by
  unfold avg
  simp only [Matrix.mulVec_apply_eq_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hm.col, one_mul]

theorem stoch_abs {M : Mat N} (hm : Stoch M) {c : Vec N}
    (hc : ∀ i, |c i| ≤ 1) (i : Fin N) : |(M *ᵥ c) i| ≤ 1 := by
  rw [Matrix.mulVec_apply_eq_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ j, M i j := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (hm.entry i j)]
      exact mul_le_of_le_one_right (hm.entry i j) (hc j)
    _ = 1 := hm.row i

variable [hN0 : NeZero N]
include hN0

theorem avg_abs {c : Vec N} (hc : ∀ i, |c i| ≤ 1) : |avg c| ≤ 1 := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0.out)
  rw [avg, abs_div, abs_of_pos hN, div_le_iff₀ hN, one_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ => hc j
    _ = (N : ℝ) := by simp

private theorem mix_gap {M : Mat N} (hm : Stoch M) (hcl : Close M)
    (c : Vec N) (d : ℝ) (i : Fin N) :
    |(M *ᵥ c) i - avg c| ≤ (1 / 1024 : ℝ) * avg (fun j => |c j - d|) := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0.out)
  have heq : (M *ᵥ c) i - avg c = ∑ j, (M i j - (N:ℝ)⁻¹) * (c j - d) := by
    rw [Matrix.mulVec_apply_eq_sum, avg]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hm.row, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [heq]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ j, (1/1024 : ℝ) / N * |c j - d| := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hcl i j) (abs_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, avg]; ring

private theorem first_gap {c : Vec N} (hc : ∀ i, |c i| ≤ 1) :
    ∃ d : ℝ, avg (fun j => |c j - d|) = 1 - |avg c| := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0.out)
  rcases le_total 0 (avg c) with h | h
  · refine ⟨1, ?_⟩
    rw [abs_of_nonneg h, avg, avg]
    simp only [abs_of_nonpos (sub_nonpos.mpr (abs_le.mp (hc _)).2), neg_sub,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · refine ⟨-1, ?_⟩
    rw [abs_of_nonpos h, avg, avg]
    simp only [abs_of_nonneg (sub_nonneg.mpr (abs_le.mp (hc _)).1),
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

theorem damp {M : Mat N} (hm : Stoch M) (hcl : Close M) {c : Vec N}
    (hc : ∀ i, |c i| ≤ 1) (k : ℕ) (i : Fin N) :
    |((M^(k+1)) *ᵥ c) i| ≤ 1 ∧
    |((M^(k+1)) *ᵥ c) i - avg c| ≤ (1/1024 : ℝ)^k * (1/512) * (1-|avg c|) := by
  refine ⟨stoch_abs (stoch_pow hm _) hc i, ?_⟩
  induction k generalizing i with
  | zero =>
    obtain ⟨d, hd⟩ := first_gap hc
    rw [pow_zero, zero_add, pow_one]
    refine (mix_gap hm hcl c d i).trans ?_
    rw [hd]
    linarith [avg_abs hc]
  | succ k ih =>
    have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0.out)
    let v := (M^(k+1)) *ᵥ c
    let B := (1/1024 : ℝ)^k * (1/512) * (1-|avg c|)
    have hh : avg (fun j => |v j - avg c|) ≤ B := by
      rw [avg, div_le_iff₀ hN]
      calc
        _ ≤ ∑ _j : Fin N, B := Finset.sum_le_sum fun j _ => ih j
        _ = _ := by simp [mul_comm]
    have hp := mix_gap hm hcl v (avg c) i
    have havg : avg v = avg c := avg_mulVec (stoch_pow hm _) _
    rw [havg] at hp
    rw [pow_succ' M (k+1), ← Matrix.mulVec_mulVec, pow_succ]
    refine hp.trans ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 1/1024)).trans ?_)
    unfold B
    exact le_of_eq (by ring)

end
end Gossip
