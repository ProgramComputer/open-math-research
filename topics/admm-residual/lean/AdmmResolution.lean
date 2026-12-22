import AdmmBridge
import AdmmChain
import AdmmFinish

/-! Sharp last-iterate primal feasibility for ordinary two-block ADMM. -/
open scoped InnerProductSpace
namespace Admm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

set_option maxHeartbeats 1500000 in
private lemma final_energy {n a b M f g f₁ : ℝ} (hn : 4 ≤ n)
    (X Z x u v z d E J : H)
    (hw : pot n X Z u d X f g + 2*⟪v,x-X⟫_ℝ - 2*f₁ +
      (a-1)*(1/n*‖E‖^2) + b*(1/n*‖J‖^2) + 2*⟪X,E⟫_ℝ + M ≤ ‖v‖^2)
    (ht : 0 ≤ 2*(f-f₁)-2*⟪v-(x+z),X-x⟫_ℝ-a*‖X-x‖^2)
    (hf : 0 ≤ 2*⟪u+d,X⟫_ℝ - 2*f - a*‖X‖^2)
    (hg : 0 ≤ 2*⟪u,Z⟫_ℝ - 2*g - b*‖Z‖^2) :
    ‖u‖^2+n^2*‖X+Z‖^2+‖z+(x-X)‖^2+2*‖x‖^2+2*⟪X,E-x⟫_ℝ+M+
    (n-1)^2*‖d‖^2-2*n*⟪d,X⟫_ℝ+
    (a-1)*(1/n*‖E‖^2+n*‖X‖^2+‖x-X‖^2)+b/n*‖J‖^2+n*b*‖Z‖^2 ≤ ‖v‖^2+‖z‖^2 := by
  have hp : 0 ≤ n := by linarith
  have hu := mul_nonneg hp (add_nonneg hf hg)
  simp only [pot, sub_self, inner_zero_left, ← real_inner_self_eq_norm_sq, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_right,
    real_inner_comm] at hw ht hu ⊢
  simp only [div_eq_mul_inv] at hw ⊢
  linarith only [hw, ht, hu]

private lemma monotone {a p q : ℝ} (U W : H)
    (h : 0 ≤ 2*(p-q)-2*⟪W,U⟫_ℝ-a*‖U‖^2)
    (B : H) (g : 0 ≤ 2*(q-p)-2*⟪B,-U⟫_ℝ-a*‖-U‖^2) :
    a*‖U‖^2 ≤ ⟪U,B-W⟫_ℝ := by
  rw [inner_neg_right, norm_neg] at g
  rw [inner_sub_right, real_inner_comm B U, real_inner_comm W U]
  linarith only [h, g]

theorem estimate : Estimate := by
  intro H _ _ n a b x z u F G hn ha hb D
  obtain ⟨E,J,M,hu,hm,hw⟩ := chain hn ha hb D
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  have hp : 1 ≤ n-1 := by omega
  have hp' : n-1 ≤ n := by omega
  have hv : u 1 + (z 1 - z 0) = u 0 - (x 1 + z 0) := by
    rw [show u 0 = u 1 + (x 1 + z 1) from D.step 1 le_rfl hn1]
    abel
  have hf := D.cmpF 1 n le_rfl hn1 hn1 le_rfl
  rw [hv] at hf
  have base := final_energy hn' (x n) (z n) (x 1) (u n) (u 0) (z 0) (z n-z (n-1))
    E J hw hf D.highF D.highG
  rw [hu] at base hf
  rw [hu]
  apply finish hn' ha hb (x n) (z n) (x 1 - x n) (u n) (z 0) (z n-z (n-1)) E J hm
  · rw [← neg_sub (x 1) (x n)] at hf
    have h := monotone (x 1 - x n) _ (D.cmpF n 1 hn1 le_rfl le_rfl hn1) _ hf
    rw [add_sub_cancel]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right,
      ← real_inner_self_eq_norm_sq] at h ⊢
    linarith only [h]
  · have hg := D.cmpG n (n-1) hn1 le_rfl hp hp'
    rw [← neg_sub (z n) (z (n-1))] at hg
    have h := monotone (z n-z (n-1)) _ (D.cmpG (n-1) n hp hp' hn1 le_rfl) _ hg
    rw [D.step n hn1 le_rfl, sub_add_cancel_left, inner_neg_right] at h
    linarith only [h, mul_nonneg hb.le (sq_nonneg ‖z n-z (n-1)‖)]
  · rw [add_sub_cancel]
    exact base

/-- The second conjectured bound following Example 3, printed p. 261. -/
theorem resolution : Claim := bridge estimate

#print axioms estimate
#print axioms resolution
end Admm
