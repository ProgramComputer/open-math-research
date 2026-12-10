import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace Four

noncomputable section

/-- The initial difference with weights at one and two strides. -/
def difference (D : ℕ → ℝ) (k : ℕ) (r s : ℝ) (n : ℕ) : ℝ :=
  D n - r * D (n-k) - s * D (n-2*k)

private def lagA (a : Fin 105 → ℝ) (i : ℕ) : ℝ :=
  if h : i < 105 then a ⟨i, h⟩ else 0

/-- Lag weights after subtracting the two earlier determinants. -/
def lagB (a : Fin 105 → ℝ) (r s : ℝ) : ℕ → ℝ
  | 0 => -1
  | 1 => lagA a 0 - r
  | j+2 => lagA a (j+1) + r*lagB a r s (j+1) + s*lagB a r s j

theorem lagB_zero (a : Fin 105 → ℝ) (r s : ℝ) : lagB a r s 0 = -1 := rfl

theorem lagB_one (a : Fin 105 → ℝ) (r s : ℝ) : lagB a r s 1 = a 0 - r := rfl

theorem lagB_step (a : Fin 105 → ℝ) (r s : ℝ) (j : ℕ) (hj : j+1 < 105) :
    lagB a r s (j+2) = a ⟨j+1, hj⟩ + r*lagB a r s (j+1) + s*lagB a r s j := by
  rw [lagB, lagA, dif_pos hj]

private theorem telescope (a : Fin 105 → ℝ) (r s : ℝ) (X : ℕ → ℝ) (j : ℕ)
    (hj : j+1 ≤ 105) :
    let b := lagB a r s
    (∑ i ∈ Finset.range (j+1), lagA a i * X (106-i)) =
      (∑ i ∈ Finset.range (j+1), b (i+1) *
        (X (106-i) - r*X (105-i) - s*X (104-i))) +
      r*X 106 + s*X 105 +
      b (j+1)*(r*X (105-j)+s*X (104-j)) + b j*s*X (105-j) := by
  dsimp only
  induction j with
  | zero => simp only [Finset.sum_range_one, Nat.sub_zero, zero_add, lagB]; ring
  | succ j ih =>
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [ih (by omega)]
    have h1 : 105-j = 106-(j+1) := by omega
    have h2 : 104-j = 105-(j+1) := by omega
    rw [h1, h2]
    rw [show lagB a r s (j+1+1) = lagA a (j+1) + r*lagB a r s (j+1) + s*lagB a r s j from rfl]
    ring

/-- The 105 lower determinant lags cancel exactly against the weighted differences. -/
private theorem cancellation (D : ℕ → ℝ) (a : Fin 105 → ℝ) (k : ℕ) (r s : ℝ)
    (hrec : ∀ n, D (n+105*k) = ∑ i : Fin 105, a i * D (n+(104-i.val)*k)) (m : ℕ) :
    let b := lagB a r s
    difference D k r s (m+107*k) =
      (∑ i ∈ Finset.range 104, b (i+1) * difference D k r s (m+(106-i)*k)) +
      b 104 * s * D (m+k) + b 105 * D (m+2*k) := by
  dsimp only
  let X (i : ℕ) := D (m+i*k)
  have hr : X 107 = ∑ i ∈ Finset.range 105, lagA a i * X (106-i) := by
    dsimp only [X]
    rw [show m+107*k = (m+2*k)+105*k by ring, hrec]
    calc
      _ = ∑ i : Fin 105, lagA a i.val * D (m + 2*k + (104-i.val)*k) := by
        simp [lagA]
      _ = _ := by
        rw [Fin.sum_univ_eq_sum_range (fun i => lagA a i * D (m + 2*k + (104-i)*k))]
        apply Finset.sum_congr rfl
        intro i hi
        have hh : i < 105 := Finset.mem_range.mp hi
        rw [show 106-i = (104-i)+2 by omega, Nat.add_mul]
        ring
  have diff (i : ℕ) (hi : 2 ≤ i) :
      difference D k r s (m+i*k) = X i - r*X (i-1) - s*X (i-2) := by
    have h1 : i*k = (i-1)*k+k := by
      conv_lhs => rw [show i = i-1+1 by omega, Nat.add_mul, one_mul]
    have h2 : i*k = (i-2)*k+2*k := by
      conv_lhs => rw [show i = i-2+2 by omega, Nat.add_mul]
    unfold difference
    dsimp only [X]
    rw [show m+i*k-k = m+(i-1)*k by omega, show m+i*k-2*k = m+(i-2)*k by omega]
  have he (i : ℕ) (hi : i < 105) :
      difference D k r s (m+(106-i)*k) =
        X (106-i) - r*X (105-i) - s*X (104-i) := by
    rw [diff _ (by omega), show 106-i-1 = 105-i by omega,
      show 106-i-2 = 104-i by omega]
  rw [diff 107 (by omega), hr, telescope a r s X 104 (by decide), Finset.sum_range_succ]
  simp only [Nat.reduceAdd, Nat.reduceSub]
  have hsum :
      (∑ x ∈ Finset.range 104,
        lagB a r s (x+1) * (X (106-x) - r*X (105-x) - s*X (104-x))) =
      ∑ i ∈ Finset.range 104,
        lagB a r s (i+1) * difference D k r s (m+(106-i)*k) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [he i (by have := Finset.mem_range.mp hi; omega)]
  rw [hsum]
  rw [show D (m+k) = X 1 by simp [X], show D (m+2*k) = X 2 by rfl]
  ring

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
attribute [local irreducible] lagB

/-- The inductive positivity test for a stride-one or stride-two determinant recurrence. -/
theorem propagate_positive (D : ℕ → ℝ) (a : Fin 105 → ℝ) (k : ℕ) (r s : ℝ)
    (hk : 0 < k) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrec : ∀ n, D (n+105*k) = ∑ i : Fin 105, a i * D (n+(104-i.val)*k))
    (hb : ∀ j, 1 ≤ j → j ≤ 105 → 0 < lagB a r s j)
    (hD : ∀ n, 7 ≤ n → n < 7+2*k → 0 < D n)
    (hE : ∀ n, 7+2*k ≤ n → n < 7+107*k → 0 < difference D k r s n) :
    ∀ n, 7 ≤ n → 0 < D n := by
  suffices H : ∀ n, 7 ≤ n → 0 < D n ∧ (7+2*k ≤ n → 0 < difference D k r s n) by
    exact fun n hn => (H n hn).1
  intro n
  induction n using Nat.strong_induction_on
  · rename_i n ih
    intro hn
    by_cases hsmall : n < 7+2*k
    · exact ⟨hD n hn hsmall, fun h => False.elim (by omega)⟩
    have hd : 0 < difference D k r s n := by
      by_cases hmid : n < 7+107*k
      · exact hE n (by omega) hmid
      let m := n - 107*k
      have hm : 7 ≤ m := by dsimp [m]; omega
      have hmn : m+107*k = n := by dsimp [m]; omega
      rw [← hmn, cancellation D a k r s hrec]
      have hscale : ∀ i < 107, m+i*k < n := by
        intro i hi
        rw [← hmn]
        exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hi hk) _
      have hscale' : ∀ i, 2 ≤ i → 7+2*k ≤ m+i*k := by
        intro i hi
        exact Nat.add_le_add hm (Nat.mul_le_mul_right k hi)
      have hX1 : 0 < D (m+k) := (ih (m+k) (by simpa using hscale 1 (by decide))
        (by omega)).1
      have hX2 : 0 < D (m+2*k) := (ih (m+2*k) (hscale 2 (by decide)) (by omega)).1
      refine add_pos_of_nonneg_of_pos ?_ ?_
      · apply add_nonneg
        · apply Finset.sum_nonneg
          intro i hi
          have hi' := Finset.mem_range.mp hi
          apply mul_nonneg (hb (i+1) (by omega) (by omega)).le
          have hmin := hscale' (106-i) (by omega)
          exact (ih _ (hscale (106-i) (by omega)) (by omega)).2 hmin |>.le
        · exact mul_nonneg (mul_nonneg (hb 104 (by decide) (by decide)).le hs) hX1.le
      · exact mul_pos (hb 105 (by decide) (by decide)) hX2
    have h₁ := (ih (n-k) (by omega) (by omega)).1
    have h₂ := (ih (n-2*k) (by omega) (by omega)).1
    refine ⟨?_, fun _ => hd⟩
    have eq : D n = difference D k r s n + r*D (n-k) + s*D (n-2*k) := by
      unfold difference
      ring
    rw [eq]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hd (mul_nonneg hr h₁.le))
      (mul_nonneg hs h₂.le)

end
end Four
