import AdmmChain
import AdmmDualFinish

/-! Apply the weighted chain from the primal residual proof. Keep both function
values in the terminal potential to control the dual objective. -/
open scoped InnerProductSpace
namespace Admm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

set_option maxHeartbeats 1500000 in
private lemma final_energy {n a b M f g f₁ : ℝ}
    (X Z x u v z d E J : H)
    (hw : pot n X Z u d X f g + 2*⟪v,x-X⟫_ℝ - 2*f₁ +
      (a-1)*(1/n*‖E‖^2) + b*(1/n*‖J‖^2) + 2*⟪X,E⟫_ℝ + M ≤ ‖v‖^2)
    (ht : 0 ≤ 2*(f-f₁)-2*⟪v-(x+z),X-x⟫_ℝ-a*‖X-x‖^2) :
    ‖u+n • (X+Z)‖^2 - 2*n*(f+g) + ‖z+(x-X)‖^2+2*‖x‖^2+2*⟪X,E-x⟫_ℝ+M+
    (n-1)^2*‖d‖^2-n*‖X‖^2+
    (a-1)*(1/n*‖E‖^2+‖x-X‖^2)+b/n*‖J‖^2 ≤ ‖v‖^2+‖z‖^2 := by
  simp only [pot, sub_self, inner_zero_left, ← real_inner_self_eq_norm_sq, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_right,
    real_inner_comm] at hw ht ⊢
  simp only [div_eq_mul_inv] at hw ⊢
  linarith only [hw, ht]

private lemma monotone {a p q : ℝ} (U W : H)
    (h : 0 ≤ 2*(p-q)-2*⟪W,U⟫_ℝ-a*‖U‖^2)
    (B : H) (g : 0 ≤ 2*(q-p)-2*⟪B,-U⟫_ℝ-a*‖-U‖^2) :
    a*‖U‖^2 ≤ ⟪U,B-W⟫_ℝ := by
  rw [inner_neg_right, norm_neg] at g
  rw [inner_sub_right, real_inner_comm B U, real_inner_comm W U]
  linarith only [h, g]

def DualEstimate : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (n : ℕ) (a b : ℝ) (x z u : ℕ → H) (F G : ℕ → ℝ),
    4 ≤ n → 1 ≤ a → 0 < b → Data n a b x z u F G →
    (4*(n:ℝ) + 2*(a*b/(a+b))) *
      (⟪u n,x n+z n⟫_ℝ - (F n+G n) + ‖z n-z (n-1)‖^2/2) ≤
      ‖u 0‖^2 + ‖z 0‖^2

theorem dual_estimate : DualEstimate := by
  intro H _ _ n a b x z u F G hn ha hb D
  obtain ⟨E,J,M,hu,hm,hw⟩ := chain hn ha hb D
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  have hv : u 1 + (z 1 - z 0) = u 0 - (x 1 + z 0) := by
    rw [show u 0 = u 1 + (x 1 + z 1) from D.step 1 le_rfl hn1]
    abel
  have hf := D.cmpF 1 n le_rfl hn1 hn1 le_rfl
  rw [hv] at hf
  have base := final_energy (x n) (z n) (x 1) (u n) (u 0) (z 0) (z n-z (n-1))
    E J hw hf
  rw [hu] at base hf
  rw [hu]
  apply dual_finish (F := F n) (G := G n) hn' ha hb (x n) (z n) (x 1 - x n) (u n) (z 0) (z n-z (n-1)) E J hm
  · rw [← neg_sub (x 1) (x n)] at hf
    have h := monotone (x 1 - x n) _ (D.cmpF n 1 hn1 le_rfl le_rfl hn1) _ hf
    rw [add_sub_cancel]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right,
      ← real_inner_self_eq_norm_sq] at h ⊢
    linarith only [h]
  · exact D.lowF n hn1 le_rfl
  · exact D.lowG n hn1 le_rfl
  · rw [add_sub_cancel]
    exact base

end Admm
