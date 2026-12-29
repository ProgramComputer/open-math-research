import ProfileShape
import ProfileScale

/-!
# Scalar profiles for the subgradient span lower bound

Indices start at zero. After N steps the method has no displacement in
coordinate N. Its intercept therefore gives a lower bound on the final gap.
-/

noncomputable section
namespace Inexact

open Profile

private theorem terminal_value {κ D q α p b t r : ℝ} {m : ℕ}
    (hm : 1 ≤ (m : ℝ)) (hα : 1 ≤ α) (hp' : p ≤ 1)
    (hb : 0 < b) (hr : (m : ℝ) ≤ r)
    (hval : b = benchmark κ D q m / (α ^ p) ^ 2)
    (ht : t = p * b / (r + 1))
    (ha : α = 1 + 1 / Real.sqrt m) :
    loss m * benchmark κ D q m ≤ b - t / 2 := by
  have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm
  have ha0 := lt_of_lt_of_le zero_lt_one hα
  have hap := Real.rpow_pos_of_pos ha0 p
  have hap' : α ^ p ≤ α := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hα hp'
  have hbp : 0 ≤ benchmark κ D q m := by
    rw [← (eq_div_iff (pow_pos hap 2).ne').mp hval]
    positivity
  have hbase : benchmark κ D q m / α ^ 2 ≤ b := by
    rw [hval]
    exact div_le_div_of_nonneg_left hbp (pow_pos hap 2)
      ((sq_le_sq₀ hap.le ha0.le).mpr hap')
  have hnum : 0 ≤ 1 - 1 / (2 * (m : ℝ)) := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ))).mpr (by linarith)
  have hrt : 0 < r + 1 := by linarith
  have ht' : t ≤ b / (m : ℝ) := by
    rw [ht]
    calc
      p * b / (r + 1) ≤ b / (r + 1) :=
        div_le_div_of_nonneg_right (mul_le_of_le_one_left hb.le hp') hrt.le
      _ ≤ _ := div_le_div_of_nonneg_left hb.le hm0 (by linarith)
  calc
    loss m * benchmark κ D q m =
        (1 - 1 / (2 * (m : ℝ))) * (benchmark κ D q m / α ^ 2) := by
      unfold loss
      rw [← ha]
      ring
    _ ≤ (1 - 1 / (2 * (m : ℝ))) * b := mul_le_mul_of_nonneg_left hbase hnum
    _ = b - (b / (m : ℝ)) / 2 := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ b - t / 2 := by linarith only [ht']

/-- Choose the slopes, intercepts and quadratic costs for all coordinates.
The construction works for both endpoints and for every interior exponent. -/
theorem exists_profile (κ D q : ℝ) (N : ℕ) (hκ : 0 < κ) (hD : 0 < D)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ∃ a b t : ℕ → ℝ,
      (∀ i, 0 < a i) ∧
      (∀ i, 0 < b i) ∧
      (∀ i, 0 ≤ t i) ∧
      (∀ i, t i ≤ b i - b (i + 1)) ∧
      (∀ i (δ : ℝ), 0 < δ → δ ^ q * a i ^ 2 / κ ≤ t i + δ) ∧
      (∀ i, b i = a i * (D / Real.sqrt (N + 1 : ℕ))) ∧
      loss (N + 1) * benchmark κ D q (N + 1) ≤ b N - t N / 2 := by
  let m : ℕ := N + 1
  let s := Real.sqrt m
  let α := 1 + 1 / s
  let p := (1 - q) / (1 + q)
  let C := scale κ D q m α p
  let r (i : ℕ) := s + ((i + 1 : ℕ) : ℝ)
  let b (i : ℕ) := C / r i ^ p
  let a (i : ℕ) := b i * s / D
  let H (i : ℕ) := b i / ((1 + q) * (r i + 1))
  let t (i : ℕ) := (1 - q) * H i
  have hm1 : 1 ≤ (m : ℝ) := by
    change 1 ≤ ((N + 1 : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_one]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hm : 0 < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm1
  have hs : 0 < s := Real.sqrt_pos.mpr hm
  have hα1 : 1 ≤ α := le_add_of_nonneg_right (by positivity : 0 ≤ 1 / s)
  have hα : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  have hd : 0 < 1 + q := by positivity
  have hpq : p = (1 - q) / (1 + q) := rfl
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hq') hd.le
  have hp' : p ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hC : 0 < C := scale_pos hκ hD hq hm hα
  have hr (i : ℕ) : 0 < r i := add_pos_of_pos_of_nonneg hs (Nat.cast_nonneg _)
  have hb (i : ℕ) : 0 < b i := div_pos hC (Real.rpow_pos_of_pos (hr i) p)
  have hH (i : ℕ) : 0 < H i :=
    div_pos (hb i) (mul_pos hd (add_pos (hr i) zero_lt_one))
  refine ⟨a, b, t, fun i => div_pos (mul_pos (hb i) hs) hD, hb,
    fun i => mul_nonneg (sub_nonneg.mpr hq') (hH i).le, ?_, ?_, ?_, ?_⟩
  · intro i
    have hstep : r (i + 1) = r i + 1 := by
      unfold r
      rw [Nat.cast_add (i + 1) 1, Nat.cast_one, add_assoc s]
    change (1 - q) * (b i / ((1 + q) * (r i + 1))) ≤ b i - C / r (i + 1) ^ p
    rw [hstep]
    exact spacing hC (hr i) hq hp hp' hpq
  · intro i δ hδ
    have hshift : r i + 1 ≤ α * r i := by
      have hsr : s ≤ r i := le_add_of_nonneg_right (Nat.cast_nonneg _)
      calc
        r i + 1 = r i + (1 / s) * s := by rw [div_mul_cancel₀ _ hs.ne']
        _ ≤ r i + (1 / s) * r i :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hsr (by positivity))
        _ = α * r i := by unfold α; ring
    exact all_tolerances (κ := κ) (a := a i) hq hq' (hH i)
      (slope_bound hκ hD hq hq' hm hα hpq (hr i) hshift) δ hδ
  · intro i
    change b i = (b i * s / D) * (D / s)
    field_simp
  · have hrN : r N = (m : ℝ) * α := by
      have hs2 : s * s = (m : ℝ) := Real.mul_self_sqrt hm.le
      change s + (m : ℝ) = (m : ℝ) * (1 + 1 / s)
      rw [← hs2, mul_add, mul_one, mul_assoc, mul_div_cancel₀ _ hs.ne', mul_one, add_comm]
    have hval : b N = benchmark κ D q m / (α ^ p) ^ 2 := by
      change C / r N ^ p = _
      rw [hrN]
      exact last_intercept hq hm hα hpq
    have ht : t N = p * b N / (r N + 1) := by
      change (1 - q) * (b N / ((1 + q) * (r N + 1))) =
        ((1 - q) / (1 + q)) * b N / (r N + 1)
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    have hrm : (m : ℝ) ≤ r N := le_add_of_nonneg_left hs.le
    exact terminal_value hm1 hα1 hp' (hb N) hrm hval ht rfl

end Inexact
