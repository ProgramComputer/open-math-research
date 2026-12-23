import AdmmDualQuestion
import AdmmDualEstimate
import AdmmSupport

/-!
# Reduction of ordinary ADMM to the normalized dual estimate

Adapted from AdmmBridge in the primal residual proof. Center the block images at a feasible saddle point, add the saddle multiplier
to the block objective slopes and divide the two objectives by the penalty.
-/

open scoped InnerProductSpace
namespace Admm

variable {X H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def cost (A : X →ₗ[ℝ] H) (f : X → ℝ) (xs : X) (ls : H) (t : ℝ) (x : X) : ℝ :=
  (f x - f xs + ⟪ls, A (x - xs)⟫_ℝ) / t

private lemma cost_self (A : X →ₗ[ℝ] H) (f : X → ℝ) (xs : X) (ls : H) (t : ℝ) :
    cost A f xs ls t xs = 0 := by simp [cost]

private lemma compare_cost {A : X →ₗ[ℝ] H} {f : X → ℝ} {xs x y : X}
    {ls l d : H} {c t : ℝ} (ht : 0 < t) (hd : t • d = ls - l)
    (hs : f x + ⟪-l, A (y - x)⟫_ℝ + c/2 * ‖A (y - x)‖^2 ≤ f y) :
    0 ≤ 2 * (cost A f xs ls t y - cost A f xs ls t x) -
      2 * ⟪d, A (y - xs) - A (x - xs)⟫_ℝ - c/t * ‖A (y - xs) - A (x - xs)‖ ^ 2 := by
  rw [← map_sub, sub_sub_sub_cancel_right]
  have hlin : ⟪ls, A (y - xs)⟫_ℝ - ⟪ls, A (x - xs)⟫_ℝ = ⟪ls, A (y - x)⟫_ℝ := by
    rw [← inner_sub_right, ← map_sub, sub_sub_sub_cancel_right]
  have hprod : t * ⟪d, A (y - x)⟫_ℝ = ⟪ls, A (y - x)⟫_ℝ - ⟪l, A (y - x)⟫_ℝ := by
    rw [← real_inner_smul_left, hd, inner_sub_left]
  rw [inner_neg_left] at hs
  unfold cost
  apply le_of_mul_le_mul_right _ ht
  rw [zero_mul, sub_mul, sub_mul, mul_assoc, sub_mul, div_mul_cancel₀ _ ht.ne',
      div_mul_cancel₀ _ ht.ne', mul_right_comm (c / t), div_mul_cancel₀ _ ht.ne']
  linarith only [hs, hlin, hprod]

private lemma lower_cost {A : X →ₗ[ℝ] H} {f : X → ℝ} {xs y : X}
    {ls : H} {c t : ℝ} (ht : 0 < t)
    (hs : f xs + ⟪-ls, A (y - xs)⟫_ℝ + c/2 * ‖A (y - xs)‖^2 ≤ f y) :
    0 ≤ 2 * cost A f xs ls t y - c/t * ‖A (y - xs)‖ ^ 2 := by
  simpa [cost_self] using compare_cost (xs := xs) (d := 0) (ls := ls) ht (by simp) hs

private lemma upper_cost {A : X →ₗ[ℝ] H} {f : X → ℝ} {xs x : X}
    {ls l d : H} {c t : ℝ} (ht : 0 < t) (hd : t • d = ls - l)
    (hs : f x + ⟪-l, A (xs - x)⟫_ℝ + c/2 * ‖A (xs - x)‖^2 ≤ f xs) :
    0 ≤ 2 * ⟪d, A (x - xs)⟫_ℝ - 2 * cost A f xs ls t x - c/t * ‖A (x - xs)‖ ^ 2 := by
  have h := compare_cost (xs := xs) ht hd hs
  rw [cost_self, sub_self, map_zero, zero_sub, zero_sub, inner_neg_right, norm_neg] at h
  linarith only [h]

/-- An arbitrary unaugmented Lagrangian comparison at the final multiplier.
The first-block support is displaced by d, while the second is exact. -/
private lemma comparison {a b F G F' G' : ℝ} (ha : 1 ≤ a) (hb : 0 < b)
    (u d X Z V W : H)
    (hf : 0 ≤ 2*(F'-F) - 2*⟪u+d,V-X⟫_ℝ - a*‖V-X‖^2)
    (hg : 0 ≤ 2*(G'-G) - 2*⟪u,W-Z⟫_ℝ - b*‖W-Z‖^2) :
    ⟪u,V+W⟫_ℝ - (F'+G') ≤ ⟪u,X+Z⟫_ℝ - (F+G) + ‖d‖^2/2 := by
  have hs := sq_nonneg ‖d+(V-X)‖
  rw [norm_add_sq_real] at hs
  rw [inner_add_left, inner_sub_right] at hf
  rw [inner_sub_right] at hg
  rw [inner_add_right, inner_add_right]
  linarith only [hf, hg, hs, mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg ‖V-X‖),
    mul_nonneg hb.le (sq_nonneg ‖W-Z‖)]

private lemma unscale {c₁ c₂ t : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) (ht : 0 < t)
    (N : ℕ) (p q : H) (L : ℝ)
    (h : (4*(N:ℝ) + 2*((c₁/t)*(c₂/t)/(c₁/t+c₂/t))) * (L/t) ≤
      ‖t⁻¹ • p‖^2 + ‖q‖^2) :
    L ≤ (‖p‖^2 + t^2 * ‖q‖^2) / (4*(N:ℝ)*t + 2*c₁*c₂/(c₁+c₂)) := by
  apply (le_div_iff₀ (by positivity : 0 < 4*(N:ℝ)*t + 2*c₁*c₂/(c₁+c₂))).2
  have hc : t * (4*(N:ℝ) + 2*((c₁/t)*(c₂/t)/(c₁/t+c₂/t))) =
      4*(N:ℝ)*t + 2*c₁*c₂/(c₁+c₂) := by
    rw [← add_div]
    field_simp
  have hp : t^2 * ‖t⁻¹ • p‖^2 = ‖p‖^2 := by
    rw [← mul_pow, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
      ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  have m := mul_le_mul_of_nonneg_left h (sq_nonneg t)
  rw [mul_add (t^2) (‖_‖^2), hp, sq t, mul_assoc t t, ← mul_assoc t _ (L/t), hc,
    mul_left_comm t, mul_div_cancel₀ _ ht.ne', mul_comm _ L] at m
  simpa only [sq] using m

universe u v w

/-- Any proof of the normalized estimate gives the conjecture for the original
ADMM iterates and penalty, including the unrestricted initialization. -/
theorem dual_bridge (h : DualEstimate.{w}) : DualClaim.{u,v,w} := by
  intro X Z H _ _ _ _ _ _ D E f g A B b c₁ c₂ t N xs zs ls x z l
    h₁ h₂ ht htc hN hf hg hxs hzs hfeas hsaddle hsteps
  let p := fun i => A (x i - xs)
  let q := fun i => B (z i - zs)
  let u := fun i => t⁻¹ • (ls - l i)
  let F := fun i => cost A f xs ls t (x i)
  let G := fun i => cost B g zs ls t (z i)
  have hu (i : ℕ) : t • u i = ls - l i := smul_inv_smul₀ ht.ne' _
  have hr (i : ℕ) : p i + q i = A (x i) + B (z i) - b := by
    dsimp [p, q]
    rw [map_sub, map_sub, ← hfeas]
    abel
  have hx (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ N) : x i ∈ D := by
    rw [← Nat.sub_add_cancel hi]
    exact (hsteps (i-1) (by omega)).1
  have hz (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ N) : z i ∈ E := by
    rw [← Nat.sub_add_cancel hi]
    exact (hsteps (i-1) (by omega)).2.1
  have hl (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ N) :
      l i = l (i-1) + t • (A (x i) + B (z i) - b) := by
    have he := (hsteps (i-1) (by omega)).2.2.2.2
    rwa [Nat.sub_add_cancel hi] at he
  have hlf (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ N) :
      t • (u i + (q i - q (i-1))) =
        ls - (l (i-1) + t • (A (x i) + (B (z (i-1)) - b))) := by
    rw [smul_add, hu, hl i hi hin]
    dsimp [q]
    rw [map_sub, map_sub, sub_sub_sub_cancel_right, smul_sub, smul_sub, smul_add,
      smul_add, smul_sub]
    abel
  have hlg (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ N) :
      t • u i = ls - (l (i-1) + t • (B (z i) + (A (x i) - b))) := by
    rw [hu, hl i hi hin, ← add_sub_assoc, add_comm (B (z i))]
  have sf (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ N) (y : X) (hy : y ∈ D) :
      f (x i) + ⟪-(l (i-1) + t • (A (x i) + (B (z (i-1)) - b))), A (y - x i)⟫_ℝ +
        c₁/2 * ‖A (y - x i)‖^2 ≤ f y := by
    apply support hf (hx i hi hin) _ y hy
    intro a ha
    have hm := (hsteps (i-1) (by omega)).2.2.1 a ha
    rwa [Nat.sub_add_cancel hi, add_sub_assoc, add_sub_assoc] at hm
  have sg (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ N) (y : Z) (hy : y ∈ E) :
      g (z i) + ⟪-(l (i-1) + t • (B (z i) + (A (x i) - b))), B (y - z i)⟫_ℝ +
        c₂/2 * ‖B (y - z i)‖^2 ≤ g y := by
    apply support hg (hz i hi hin) _ y hy
    intro a ha
    have hm := (hsteps (i-1) (by omega)).2.2.2.1 a ha
    rwa [Nat.sub_add_cancel hi, add_comm (A (x i)) (B (z i)), add_comm (A (x i)) (B a),
      add_sub_assoc, add_sub_assoc] at hm
  have hsF (a : X) (ha : a ∈ D) : f xs + ⟪ls, A xs⟫_ℝ ≤ f a + ⟪ls, A a⟫_ℝ := by
    have hs := hsaddle a ha zs hzs
    rw [← hfeas, add_sub_add_right_eq_sub, inner_sub_right] at hs
    linarith only [hs]
  have hsG (a : Z) (ha : a ∈ E) : g zs + ⟪ls, B zs⟫_ℝ ≤ g a + ⟪ls, B a⟫_ℝ := by
    have hs := hsaddle xs hxs a ha
    rw [← hfeas, add_sub_add_left_eq_sub, inner_sub_right] at hs
    linarith only [hs]
  have data : Data N (c₁/t) (c₂/t) p q u F G := by
    constructor
    · intro i hi hin
      apply smul_right_injective H ht.ne'
      change t • u (i-1) = t • (u i + (p i + q i))
      rw [smul_add, hu, hu, hl i hi hin, hr]
      abel
    · intro i hi hin
      exact lower_cost ht (support_zero hf hxs hsF _ (hx i hi hin))
    · intro i hi hin
      exact lower_cost ht (support_zero hg hzs hsG _ (hz i hi hin))
    · exact upper_cost ht (hlf N (by omega) le_rfl) (sf N (by omega) le_rfl xs hxs)
    · exact upper_cost ht (hlg N (by omega) le_rfl) (sg N (by omega) le_rfl zs hzs)
    · intro i j hi hin hj hjn
      exact compare_cost ht (hlf i hi hin) (sf i hi hin _ (hx j hj hjn))
    · intro i j hi hin hj hjn
      exact compare_cost ht (hlg i hi hin) (sg i hi hin _ (hz j hj hjn))
  have hh := h N (c₁/t) (c₂/t) p q u F G hN ((one_le_div ht).2 htc) (div_pos h₂ ht) data
  intro y hy w hw
  have hn : 1 ≤ N := by omega
  have cf := compare_cost (xs := xs) ht (hlf N hn le_rfl) (sf N hn le_rfl y hy)
  have cg := compare_cost (xs := zs) ht (hlg N hn le_rfl) (sg N hn le_rfl w hw)
  have hc := comparison ((one_le_div ht).2 htc) (div_pos h₂ ht) (u N)
    (q N-q (N-1)) (p N) (q N) (A (y-xs)) (B (w-zs)) cf cg
  have hid : ⟪u N,A (y-xs)+B (w-zs)⟫_ℝ - (cost A f xs ls t y + cost B g zs ls t w) =
      (f xs + g zs - (f y + g w + ⟪l N,A y+B w-b⟫_ℝ))/t := by
    have hyw : A y+B w-b = A (y-xs) + B (w-zs) := by
      rw [← hfeas, map_sub, map_sub]
      abel
    rw [hyw]
    unfold cost
    apply mul_right_cancel₀ ht.ne'
    rw [sub_mul, add_mul, div_mul_cancel₀ _ ht.ne', div_mul_cancel₀ _ ht.ne',
      div_mul_cancel₀ _ ht.ne', mul_comm _ t, ← real_inner_smul_left, hu, inner_sub_left,
      inner_add_right ls]
    ring
  rw [hid] at hc
  rw [norm_sub_rev (l 0) ls]
  apply unscale h₁ h₂ ht N (ls-l 0) (q 0)
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans hh

end Admm
