import Question
import Weights

/-!
# A potential for the normalized subgradient method

An auxiliary point `z` and scalar `H` relate the values of `F` around the
current iterate to its values around `z`. Evaluating that relation at
`p + g` bounds the change in the squared distance from `z` to `p`.
At the final step the choice `y = z` gives the bound directly.
-/

namespace Growth

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def Comparison (F : E → ℝ) (x z : E) (q H : ℝ) : Prop :=
  ∀ y, q * F (x + q⁻¹ • (y - z)) ≤ F y + H

/-- The shift of `z` cancels the step from `x` after multiplying by `q'`.
This expresses the next comparison point as a convex combination. -/
private lemma comparisonStep {F : E → ℝ} {x x' z g : E} {q q' H a u : ℝ}
    (cv : ∀ (v w : E) (s t : ℝ), 0 ≤ s → 0 ≤ t → s + t = 1 →
      F (s • v + t • w) ≤ s * F v + t * F w)
    (h : Comparison F x z q H) (hq : 0 < q) (hinc : q ≤ q')
    (hu : 0 < u) (hprod : a * u = q') (hx : x' = x - u⁻¹ • g) :
    Comparison F x' (z - a • g) q' (H + (q' - q) * F x) := by
  intro y
  have hq' := hq.trans_le hinc
  have he : q' * u⁻¹ = a := by rw [← hprod, mul_assoc, mul_inv_cancel₀ hu.ne', mul_one]
  let v := x + q⁻¹ • (y - z)
  let s := q'⁻¹ * q
  let t := q'⁻¹ * (q' - q)
  have hs : q' * s = q := by
    dsimp [s]
    rw [← mul_assoc, mul_inv_cancel₀ hq'.ne', one_mul]
  have ht : q' * t = q' - q := by
    dsimp [t]
    rw [← mul_assoc, mul_inv_cancel₀ hq'.ne', one_mul]
  have hsum : s + t = 1 := by
    apply mul_left_cancel₀ hq'.ne'
    rw [mul_add, hs, ht, mul_one, add_sub_cancel]
  have hpoint : x' + q'⁻¹ • (y - (z - a • g)) = s • v + t • x := by
    apply smul_right_injective E hq'.ne'
    change q' • _ = q' • _
    rw [hx, smul_add, smul_inv_smul₀ hq'.ne', smul_sub, smul_smul, he,
      smul_add q' (s • v), smul_smul, hs, smul_smul, ht]
    dsimp [v]
    rw [smul_add, smul_inv_smul₀ hq.ne']
    module
  rw [hpoint]
  have hcv := cv v x s t (mul_nonneg (inv_pos.mpr hq').le hq.le)
    (mul_nonneg (inv_pos.mpr hq').le (sub_nonneg.mpr hinc)) hsum
  refine (mul_le_mul_of_nonneg_left hcv hq'.le).trans ?_
  rw [mul_add, ← mul_assoc, hs, ← mul_assoc q' t, ht]
  exact (add_le_add_left (h y) _).trans_eq (add_assoc _ _ _)

/-- The subgradient at the current iterate gives a lower bound for
the comparison value at `p + g`. Growth supplies its upper bound. -/
private lemma support {F : E → ℝ} {x z g p : E} {q H : ℝ}
    (growth : ∀ y, F y ≤ ‖y - p‖ ^ 2 / 2)
    (h : Comparison F x z q H) (hq : 0 < q)
    (hg : ∀ y, F x + ⟪g, y - x⟫ ≤ F y) :
    q * F x - H + ‖g‖ ^ 2 / 2 ≤ ⟪z - p, g⟫ := by
  have hbound := (mul_le_mul_of_nonneg_left (hg _) hq.le).trans (h (p + g))
  rw [add_sub_cancel_left, real_inner_smul_right, mul_add,
    ← mul_assoc q q⁻¹, mul_inv_cancel₀ hq.ne', one_mul,
    inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq] at hbound
  have hupper := growth (p + g)
  rw [add_sub_cancel_left] at hupper
  rw [real_inner_comm, inner_sub_right]
  linarith only [hbound, hupper]

/-- The balance equation for the weights converts the subgradient bound
on the decrease of `F` into the squared norm term needed by the potential. -/
private lemma weightedDrop {F : E → ℝ} {x x' g : E} {a u q' c' : ℝ}
    (hu : 0 < u) (hq' : 0 < q') (ha : a ≤ 1) (hprod : a * u = q')
    (hbal : 2 * c' = q' * (1 - a)) (hg : ∀ y, F x + ⟪g, y - x⟫ ≤ F y)
    (hx : x' = x - u⁻¹ • g) :
    2 * c' * (F x - F x') ≤ a * (1 - a) * ‖g‖ ^ 2 := by
  have hdrop : F x - F x' ≤ u⁻¹ * ‖g‖ ^ 2 := by
    have h := hg x'
    rw [hx, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ← hx] at h
    linarith only [h]
  calc
    _ = (1 - a) * (q' * (F x - F x')) := by rw [hbal]; ring
    _ ≤ (1 - a) * (q' * (u⁻¹ * ‖g‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdrop hq'.le) (sub_nonneg.mpr ha)
    _ = _ := by
      rw [← mul_assoc q', ← hprod, mul_assoc a u, mul_inv_cancel₀ hu.ne']
      ring

/-- The two estimates have opposite coefficients on the squared norm
of the subgradient. Adding them gives a nonincreasing potential. -/
private lemma potentialStep {F : E → ℝ} {x x' g z p : E} {q q' H b b' U : ℝ}
    (ha : 0 ≤ b - b')
    (hs : q * F x - H + ‖g‖ ^ 2 / 2 ≤ ⟪z - p, g⟫)
    (hd : 2 * (b' * q' - U) * (F x - F x') ≤
      (b - b') * (1 - (b - b')) * ‖g‖ ^ 2) :
    ‖z - (b - b') • g - p‖ ^ 2 + 2 * b' * (H + (q' - q) * F x) -
      2 * (b' * q' - U) * F x' ≤
    ‖z - p‖ ^ 2 + 2 * b * H - 2 * (b * q - U) * F x := by
  rw [sub_right_comm, norm_sub_sq_real, real_inner_smul_right,
    ← real_inner_self_eq_norm_sq ((b - b') • g),
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith only [mul_le_mul_of_nonneg_left hs ha, hd]

/-- For a convex function bounded above by the squared distance to `p`
divided by two, the final iterate obeys the normalized objective bound.
Only subgradients at indices strictly below `n` are required. -/
theorem normalized (F : E → ℝ) (p : E) (n : ℕ) (u : ℕ → ℝ) (x g : ℕ → E)
    (cv : ∀ (v w : E) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      F (a • v + b • w) ≤ a * F v + b * F w)
    (growth : ∀ y, F y ≤ ‖y - p‖ ^ 2 / 2)
    (hu0 : u 0 = 1)
    (hu : ∀ i < n, u (i+1) = u i / 2 + Real.sqrt ((u i / 2)^2 + 2))
    (hg : ∀ i < n, ∀ y, F (x i) + ⟪g i, y - x i⟫ ≤ F y)
    (hx : ∀ i < n, x (i+1) = x i - (u (i+1))⁻¹ • g i) :
    2 * u n * F (x n) ≤ ‖x 0 - p‖ ^ 2 := by
  obtain ⟨_, B, q, hB0, hq0, hBn, hqn, hq, hstep⟩ := weights u n hu0 hu
  have hinv : ∀ i ≤ n, ∃ (z : E) (H : ℝ), Comparison F (x i) z (q i) H ∧
      ‖z - p‖ ^ 2 + 2 * B i * H - 2 * (B i * q i - u n) * F (x i) ≤ ‖x 0 - p‖ ^ 2 := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨x 0, 0, ?_, ?_⟩
      · intro y
        simp [hq0]
      · simp [hB0, hq0]
    | succ i ih =>
      obtain ⟨z, H, hc, hp⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨hu', hinc, ha, ha', hprod, hbal⟩ := hstep i hi
      have hqi := hq i (Nat.le_of_succ_le hi)
      have hs := support growth hc hqi (hg i hi)
      have hd := weightedDrop hu' (hq (i+1) hi) ha' hprod hbal (hg i hi) (hx i hi)
      exact ⟨_, _, comparisonStep cv hc hqi hinc hu' hprod (hx i hi),
        (potentialStep ha hs hd).trans hp⟩
  obtain ⟨z, H, hc, hp⟩ := hinv n le_rfl
  have hfinal := hc z
  rw [sub_self, smul_zero, add_zero, hqn] at hfinal
  rw [hBn, hqn, one_mul, sub_self, mul_zero, zero_mul, sub_zero] at hp
  linarith only [hfinal, hp, growth z]

end Growth
