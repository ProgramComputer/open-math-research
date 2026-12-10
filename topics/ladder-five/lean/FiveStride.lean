import FiveSeries

open scoped BigOperators
open Polynomial
namespace Five

noncomputable section

/-- A monic polynomial in the forward shift. -/
def stridePoly (d k : ℕ) (a : Fin d → ℝ) : ℝ[X] :=
  X^(d*k) - ∑ i : Fin d, C (a i) * X^((d-1-i.val)*k)

/-- The ascending coefficient index for an exponent below the leading term. -/
def strideIndex (d k n : ℕ) : Option (Fin d) :=
  if h : n/k < d ∧ n%k = 0 then
    some ⟨d-1-n/k, (Nat.sub_le _ _).trans_lt (by
      have hd : 0 < d := Nat.zero_lt_of_lt h.1
      omega)⟩
  else none

theorem coeff_stride (d k : ℕ) (hk : 0 < k) (a : Fin d → ℝ) (n : ℕ) :
    (stridePoly d k a).coeff n =
      if n = d*k then 1 else
        match strideIndex d k n with
        | some i => -a i
        | none => 0 := by
  simp only [stridePoly, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hn : n = d*k
  · simp only [hn, if_true]
    rw [Finset.sum_eq_zero]
    · simp
    · intro i _
      have hlt : (d - 1 - i.val)*k < d*k := Nat.mul_lt_mul_of_pos_right (by omega) hk
      rw [if_neg (by omega), mul_zero]
  · simp only [hn, if_false]
    unfold strideIndex
    by_cases h : n/k < d ∧ n%k = 0
    · rw [dif_pos h]
      have hd : 0 < d := Nat.zero_lt_of_lt h.1
      let j : Fin d := ⟨d-1-n/k, (Nat.sub_le _ _).trans_lt (by omega)⟩
      have hn' : n = (n/k)*k := by
        have ht := Nat.div_add_mod n k
        rw [h.2, add_zero, mul_comm] at ht
        exact ht.symm
      have he' : d - 1 - j.val = n/k := Nat.sub_sub_self
        (Nat.le_sub_of_add_le (Nat.succ_le_of_lt h.1))
      have he : n = (d - 1 - j.val)*k := hn'.trans (congrArg (· * k) he'.symm)
      rw [Finset.sum_eq_single j]
      · rw [if_pos he, mul_one, zero_sub]
      · intro i _ hi
        have hne : n ≠ (d-1-i.val)*k := by
          intro hb
          have hh := Nat.eq_of_mul_eq_mul_right hk (he.symm.trans hb)
          apply hi
          exact Fin.ext (by omega)
        rw [if_neg hne, mul_zero]
      · simp
    · rw [dif_neg h, Finset.sum_eq_zero]
      · simp
      · intro i _
        have hne : n ≠ (d-1-i.val)*k := by
          intro he
          apply h
          rw [he, Nat.mul_div_cancel _ hk]
          exact ⟨by omega, by simp⟩
        rw [if_neg hne, mul_zero]

theorem coeff_stride_large (d k : ℕ) (hk : 0 < k) (a : Fin d → ℝ)
    (n : ℕ) (hn : d*k < n) : (stridePoly d k a).coeff n = 0 := by
  have h : ¬ n/k < d := fun hl => (not_lt_of_ge hn.le) ((Nat.div_lt_iff_lt_mul hk).mp hl)
  simp [coeff_stride d k hk, strideIndex, hn.ne', h]

private def shift : Module.End ℝ (ℕ → ℝ) where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem shift_pow (j : ℕ) (f : ℕ → ℝ) (n : ℕ) : (shift^j) f n = f (n+j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (shift^j) f (n+1) = _
    rw [ih]
    congr 1
    omega

theorem aeval_stride (d k : ℕ) (a : Fin d → ℝ) (f : ℕ → ℝ) (n : ℕ) :
    (aeval shift (stridePoly d k a)) f n =
      f (n+d*k) - ∑ i : Fin d, a i * f (n+(d-1-i.val)*k) := by
  simp only [stridePoly, map_sub, map_sum, map_mul, map_pow, aeval_X, aeval_C,
    LinearMap.sub_apply, LinearMap.sum_apply, Pi.sub_apply, Finset.sum_apply,
    Module.End.mul_apply, Module.algebraMap_end_eq_smul_id, LinearMap.smul_apply,
    LinearMap.id_apply, Pi.smul_apply, smul_eq_mul, shift_pow]

/-- An annihilator remains an annihilator after left multiplication. -/
theorem derive_stride (d : ℕ) (a b : Fin d → ℝ) (q : ℝ[X])
    (hq : q * stridePoly d 1 a = stridePoly d 2 b)
    (f : ℕ → ℝ)
    (h : ∀ n, f (n+d*1) = ∑ i : Fin d, a i * f (n+(d-1-i.val)*1)) :
    ∀ n, f (n+d*2) = ∑ i : Fin d, b i * f (n+(d-1-i.val)*2) := by
  have hz : (aeval shift (stridePoly d 1 a)) f = 0 := by
    funext n
    rw [aeval_stride, h, sub_self]
    rfl
  intro n
  have hv : (aeval shift (stridePoly d 2 b)) f = 0 := by
    rw [← hq, map_mul, Module.End.mul_apply, hz, map_zero]
  have hvn := congrFun hv n
  rw [aeval_stride] at hvn
  exact sub_eq_zero.mp hvn

end
end Five
