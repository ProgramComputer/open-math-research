import RmBase
import Mathlib.Algebra.BigOperators.Fin

/-!
A dyadic tail with fixed total mass and arbitrarily large first moment.
The induction keeps all calculations symbolic, including the support bound.
-/

noncomputable section
namespace Reuse
namespace Ranks

/-- The part of the law on ranks at least two. -/
private structure High (n : ℕ) where
  p : Fin (n + 1) → ℝ
  g : Fin (n + 1) → ℝ
  nonneg : ∀ i, 0 ≤ p i
  lower : ∀ i, 2 ≤ g i
  upper : ∀ i, g i ≤ 2 ^ (n + 1)
  mass : ∑ i, p i = 1 / 200
  moment : ∑ i, p i * g i = (n + 2 : ℝ) / 200
  bound : ∀ x : ℝ, x * (∑ i, if x ≤ g i then p i else 0) ≤ 1 / 100

private def first : High 0 where
  p _ := 1 / 200
  g _ := 2
  nonneg _ := by norm_num
  lower _ := le_rfl
  upper _ := by norm_num
  mass := by rw [Fin.sum_univ_one]
  moment := by rw [Fin.sum_univ_one]; norm_num
  bound x := by
    rw [Fin.sum_univ_one]
    split <;> linarith

private lemma halfSum {m : ℕ} (p : Fin m → ℝ) :
    ∑ i, p i / 2 = (∑ i, p i) / 2 := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

private lemma halfTail {m : ℕ} (p g : Fin m → ℝ) (x : ℝ) :
    x * (∑ i, if x ≤ 2 * g i then p i / 2 else 0) =
      x / 2 * (∑ i, if x / 2 ≤ g i then p i else 0) := by
  rw [div_mul_eq_mul_div, mul_div_assoc, ← halfSum]
  simp only [ite_div, zero_div, div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]

/-- Double every old rank and halve each old mass. The remaining mass goes to
rank two. Only this new atom increases the first moment. -/
private def step {n : ℕ} (d : High n) : High (n + 1) where
  p := Fin.cons (1 / 400) (fun i => d.p i / 2)
  g := Fin.cons 2 (fun i => 2 * d.g i)
  nonneg := by
    rw [Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact ⟨by norm_num, fun i => div_nonneg (d.nonneg i) (by norm_num)⟩
  lower := by
    rw [Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact ⟨le_rfl, fun i => by linarith [d.lower i]⟩
  upper := by
    rw [Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    constructor
    · rw [pow_succ' _ (n + 1)]
      linarith [one_le_pow₀ (n := n + 1) (by norm_num : (1 : ℝ) ≤ 2)]
    · intro i
      rw [pow_succ' _ (n + 1)]
      exact mul_le_mul_of_nonneg_left (d.upper i) (by norm_num)
  mass := by
    rw [Fin.sum_cons, halfSum, d.mass]
    norm_num
  moment := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_succ]
    have heq : ∀ i, d.p i / 2 * (2 * d.g i) = d.p i * d.g i := fun i => by ring
    simp only [heq, d.moment]
    ring
  bound x := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    by_cases hx : x ≤ 2
    · have hall (i) : x ≤ 2 * d.g i := by linarith [d.lower i]
      simp only [ite_eq_left hx, ite_eq_left (hall _), halfSum, d.mass]
      linarith
    · rw [ite_eq_right hx, zero_add, halfTail]
      exact d.bound (x / 2)

private def high : ∀ n, High n
  | 0 => first
  | n + 1 => step (high n)

private def finish {n : ℕ} (d : High n) (hn : 10000 ≤ (n + 2 : ℝ) / 200) :
    RankKit (Fin (n + 1 + 1 + 1)) where
  p := Fin.cons (1 / 20) (Fin.cons (189 / 200) d.p)
  g := Fin.cons 0 (Fin.cons 1 d.g)
  K := 100 + 2 ^ (n + 1)
  pnonneg := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact ⟨by norm_num, by norm_num, d.nonneg⟩
  norm := by
    rw [Fin.sum_cons, Fin.sum_cons, d.mass]
    norm_num
  big := le_add_of_nonneg_right (by positivity)
  atoms := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact ⟨Or.inl trivial, Or.inr le_rfl, fun i => Or.inr (by linarith [d.lower i])⟩
  upper := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have h : 0 ≤ (2 : ℝ) ^ (n + 1) := by positivity
    exact ⟨by linarith, by linarith, fun i => by linarith [d.upper i]⟩
  low := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h (i) : d.g i ≠ 0 := by linarith [d.lower i]
    simp [h]
  mean := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, d.moment]
    linarith
  tail x _ := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    by_cases hx : x ≤ 1
    · have hall (i) : x ≤ d.g i := by linarith [d.lower i]
      simp only [ite_eq_left hx, ite_eq_left (hall _), d.mass]
      split <;> linarith
    · rw [ite_eq_right (by linarith : ¬ x ≤ 0), ite_eq_right hx, zero_add, zero_add]
      exact le_trans (d.bound x) (by norm_num)
  rare x hx := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ite_eq_right (by linarith : ¬ x ≤ 0),
      ite_eq_right (by linarith : ¬ x ≤ 1), zero_add]
    exact d.bound x

private theorem enoughLevels (n : ℕ) (hn : 10000 ≤ (n + 2 : ℝ) / 200) :
    ∃ m : ℕ, Nonempty (RankKit (Fin m)) :=
  ⟨_, ⟨finish (high n) hn⟩⟩

end Ranks

/-- A finite law satisfying all the rank hypotheses. -/
theorem rank_exists : ∃ n : ℕ, Nonempty (RankKit (Fin n)) :=
  Ranks.enoughLevels 1999998 (by norm_num)

end Reuse
