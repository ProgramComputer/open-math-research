import GridNormalization
import ColorLagGrid
import RepositoryColorAlpha
import RepositoryColorInsertion

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.FiniteIncrement
open Finset LongCycles PowerSeries LongCycleExcedances
open OpenMathResearch.LongCycleExcedances.ColorAnchor RepositoryQuotientAudit

/-- Original strict-excedance coefficient divided by its color-rank power. -/
def gridAlpha (n k p : ℕ) : ℝ := (enumerator n k).coeff p/(p:ℝ)^n

theorem grid_alpha_lower {n k q : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hq : 0 < q) :
    1/(q:ℝ)-2*(n:ℝ)*(1-1/(q:ℝ))^n ≤ gridAlpha n k q := by
  have hbase := realCount_at_least_single_cycle hq hkn
  have herr := (original_color_acceptance_error (n:=n) (by omega) hq hk).2
  rw [sub_div] at herr
  unfold gridAlpha
  linarith only [hbase,herr]

/-- At positive interior loads the two boundary mesh terms vanish. -/
private theorem full_grid_eq_physical {p n d : ℕ} (hp : 0 < p) (hd : 0 < d) (hn : d < n) :
    (∑ j ∈ range (p+1), colorLoad n d ((j:ℝ)/p)) = physicalGrid p n d := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hr : ((r+1:ℕ):ℝ) ≠ 0 := by positivity
  have h0 : colorLoad n d 0 = 0 := by simp [colorLoad,zero_pow hd.ne']
  have h1 : colorLoad n d 1 = 0 := by
    simp [colorLoad,zero_pow (show n-d ≠ 0 by omega)]
  rw [sum_range_succ,sum_range_succ',Nat.succ_eq_add_one]
  simp only [Nat.cast_zero,zero_div,h0,div_self hr,h1,add_zero]
  unfold physicalGrid binomialMixture
  simp only [Nat.add_sub_cancel,Nat.cast_succ,one_mul]

private theorem acceptance_step_on_physical_grid {n k p : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hp : 0 < p) :
    let F (m : ℕ) := realCount m p k/(p:ℝ)^m
    0 ≤ (p:ℝ)*(F (n+1)-F n) ∧ (p:ℝ)*(F (n+1)-F n) ≤ physicalGrid p n (k-1) := by
  let D := (coeff (R:=ℝ) p (colorTransform (n+1) (enumerator (n+1) k)) -
       (p:ℝ)*coeff (R:=ℝ) p (colorTransform n (enumerator n k)))/(p:ℝ)^n
  have normalized : (p:ℝ)*(realCount (n+1) p k/(p:ℝ)^(n+1)-realCount n p k/(p:ℝ)^n) = D := by
    dsimp only [D]
    rw [original_color_count_eq_transform (by omega) hk,original_color_count_eq_transform (by omega) hk,pow_succ]
    field_simp
  dsimp only
  rw [normalized]
  constructor
  · apply div_nonneg _ (by positivity)
    obtain ⟨lo,old⟩ := original_color_successor_lag hk (n:=n) p
    exact lo.trans old
  · rw [←full_grid_eq_physical hp (by omega : 0<k-1) (by omega : k-1<n)]
    apply color_lag_grid_upper (show k-1 ≤ n by omega) hp
      (fun i => coeff (R:=ℝ) i (colorTransform (n+1-k) (enumerator (n+1-k) k))) _
      (original_color_successor_exact hk (by omega : k ≤ n+1) p).le
    intro i
    rw [show n-(k-1)=n+1-k by omega, ←original_color_count_eq_transform (by omega) hk]
    exact (realCount_bounds _ _ _).2

/-- The original successor increment lies between the negative successor
transform error and the physical grid plus the old transform error. -/
theorem grid_alpha_step {n k p : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hp : 0 < p) :
    -(2*((n:ℝ)+1)*(p:ℝ)*(1-1/(p:ℝ))^(n+1)) ≤
        (p:ℝ)*(gridAlpha (n+1) k p-gridAlpha n k p) ∧
    (p:ℝ)*(gridAlpha (n+1) k p-gridAlpha n k p) ≤
        physicalGrid p n (k-1)+2*(n:ℝ)*(p:ℝ)*(1-1/(p:ℝ))^n := by
  let F (m : ℕ) := realCount m p k/(p:ℝ)^m
  have err (m : ℕ) (hm : 0 < m) :
      0 ≤ (p:ℝ)*(F m-gridAlpha m k p) ∧
      (p:ℝ)*(F m-gridAlpha m k p) ≤ 2*(m:ℝ)*(p:ℝ)*(1-1/(p:ℝ))^m := by
    have h := original_color_acceptance_error hm hp hk
    rw [sub_div] at h
    change 0 ≤ F m-gridAlpha m k p ∧ F m-gridAlpha m k p ≤ _ at h
    exact ⟨mul_nonneg (by positivity) h.1,
      (mul_le_mul_of_nonneg_left h.2 (by positivity : (0:ℝ) ≤ p)).trans_eq (by ring)⟩
  have e₀ := err n (by omega)
  have e₁ := err (n+1) (by omega)
  push_cast at e₁
  have step := acceptance_step_on_physical_grid hk hkn hp
  change 0 ≤ (p:ℝ)*(F (n+1)-F n) ∧ _ at step
  exact ⟨by linarith only [e₁.2,e₀.1,step.1],
    by linarith only [e₀.2,e₁.1,step.2]⟩

#print axioms grid_alpha_lower
#print axioms grid_alpha_step
end OpenMathResearch.FiniteIncrement
