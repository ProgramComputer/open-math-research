import TwoCycleMomentBounds

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset LongCycleBounds.Band

private theorem boundary_cost {n k : ℕ} (hn : 192 ≤ n) (hk : 2*k ≤ n)
    {θ L K : ℝ} (hS : 0 < sin θ) (hangle : 6/5 ≤ (n:ℝ)*sin θ^2)
    (hl : |L| ≤ 5/4) (hc : |K| ≤ 5/4) :
    sin ((n:ℝ)*θ)/sin θ*((2/((n+1-k:ℕ):ℝ))*L*K) ≤ 5/12 := by
  let b := n+1-k
  have hb : 0 < (b:ℝ) := by dsimp only [b]; exact_mod_cast (show 0<n+1-k by omega)
  have hnr : (192:ℝ) ≤ n := by exact_mod_cast hn
  have hnb : (n:ℝ) ≤ 2*b := by exact_mod_cast (show n ≤ 2*b by dsimp only [b]; omega)
  have hns : 15 ≤ (n:ℝ)*sin θ := by
    apply (sq_le_sq₀ (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hS.le)).mp
    have h := mul_le_mul_of_nonneg_left hangle (Nat.cast_nonneg (α:=ℝ) n)
    nlinarith only [h,hnr]
  have hbs := mul_le_mul_of_nonneg_right hnb hS.le
  have hlk := mul_le_mul hl hc (abs_nonneg K) (by norm_num : (0:ℝ) ≤ 5/4)
  have hsin : |sin ((n:ℝ)*θ)| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  apply (le_abs_self _).trans
  simp only [abs_mul,abs_div,abs_of_pos hS,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (n+1-k)),abs_of_pos (by norm_num : (0:ℝ)<2)]
  change |sin ((n:ℝ)*θ)| / sin θ*(2/(b:ℝ) * |L| * |K|) ≤ _
  calc
    _ = (|sin ((n:ℝ)*θ)| * (|L| * |K|))*2/((b:ℝ)*sin θ) := by
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ ≤ (1*((5/4)*(5/4)))*2/((b:ℝ)*sin θ) := by
      apply div_le_div_of_nonneg_right _ (mul_nonneg hb.le hS.le)
      exact mul_le_mul_of_nonneg_right (mul_le_mul hsin hlk (mul_nonneg (abs_nonneg L) (abs_nonneg K)) zero_le_one) (by norm_num)
    _ ≤ _ := by apply (div_le_iff₀ (mul_pos hb hS)).mpr; linarith only [hbs,hns]

/-- Direct middle-angle margin for the actual two-cycle permutation rows.
The normalization on each row uses its own predecessor factorial. -/
theorem two_cycle_original_determinant {n k : ℕ} (hn : 192 ≤ n) (hk : 2 ≤ k)
    (hlo : 2*k ≤ n) (hhi : n+1 < 3*k) {θ : ℝ} (hS : 0 < sin θ)
    (hC : 0 ≤ cos θ) (hangle : 6/5 ≤ (n:ℝ)*sin θ^2) :
    let r := π/sin θ
    let t := -exp (-(r*cos θ))
    let α := (n:ℝ)*θ
    1/12 < sin (α+θ)/sin θ*twoCycleNormalizedRow k n r t -
        sin α/sin θ*twoCycleNormalizedRow k (n+1) r t := by
  let r := π/sin θ
  let t := -exp (-(r*cos θ))
  let α := (n:ℝ)*θ
  let M := scaledMoment r t
  let u := sin (α+θ)/sin θ
  let v := sin α/sin θ
  let b := n+1-k
  have ht : t ≠ 1 := by dsimp only [t]; linarith only [exp_pos (-(r*cos θ))]
  have hmid (j : ℕ) (hj : k ≤ j) :
      |M j-cos ((j:ℝ)*θ)| ≤ 1/4 ∧
      |twoCycleContrast u v M j-cos (α-(j:ℝ)*θ)| ≤ 7/10 := by
    obtain ⟨h₀,h₁⟩ := two_cycle_moment_bounds (by decide : 3 ≤ 32) (by omega : 2*32 ≤ j)
      (by omega : 32*n ≤ 96*j) hS hC hangle α
    exact ⟨h₀.trans two_cycle_budget_margins.1,h₁.trans two_cycle_budget_margins.2.1⟩
  have hcenter := (two_cycle_moment_bounds (by decide : 3 ≤ 96) (by omega : 2*96 ≤ n)
    (le_refl (96*n)) hS hC hangle α).2.trans two_cycle_budget_margins.2.2
  have center : 24/25 ≤ twoCycleContrast u v M n := by
    change |twoCycleContrast u v M n - cos (α-α)| ≤ 1/25 at hcenter
    rw [sub_self,cos_zero] at hcenter
    linarith only [(abs_le.mp hcenter).1]
  have hmag (j : ℕ) (hj : k ≤ j) : |M j| ≤ 5/4 := by
    have ht := (abs_sub_abs_le_abs_sub (M j) (cos ((j:ℝ)*θ))).trans (hmid j hj).1
    have hc' := abs_le.mpr ⟨neg_one_le_cos ((j:ℝ)*θ),cos_le_one _⟩
    linarith only [ht,hc']
  have hbound := boundary_cost hn hlo hS hangle (hmag b (by dsimp only [b]; omega)) (hmag k le_rfl)
  have sq := two_cycle_square_margin (Icc k (n-k)) (fun i => 1/(i:ℝ)) M
    (fun i => twoCycleContrast u v M (n-i)) (fun i => cos ((i:ℝ)*θ))
    (fun i _ => by positivity) (two_cycle_weight_sum (by omega) hlo hhi)
    (fun i hi => (hmid i (mem_Icc.mp hi).1).1) (fun i hi => by
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
      have he : α-((n-i:ℕ):ℝ)*θ = (i:ℝ)*θ := by
        dsimp only [α]
        rw [Nat.cast_sub (by omega : i ≤ n)]
        ring
      simpa only [he] using (hmid (n-i) (by omega)).2) center hbound
  change 1/12 < u*twoCycleNormalizedRow k n r t-v*twoCycleNormalizedRow k (n+1) r t
  rw [two_cycle_row_projection hk hlo hhi r t u v ht]
  simpa only [M,u,v,α,div_eq_mul_inv,one_mul] using sq

#print axioms two_cycle_original_determinant
end OpenMathResearch.LongCycleExcedances
