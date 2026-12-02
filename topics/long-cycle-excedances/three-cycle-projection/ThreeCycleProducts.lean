import ThreeCycleCosineFloor

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real

private theorem abs_cos_unit (z : ℝ) : |cos z| ≤ 1 :=
  abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩

private theorem abs_sin_unit (z : ℝ) : |sin z| ≤ 1 :=
  abs_le.mpr ⟨neg_one_le_sin _,sin_le_one _⟩

private theorem product_perturbation {x y a b T V : ℝ}
    (hx : |x-a| ≤ T) (hy : |y-b| ≤ V) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |x*y-a*b| ≤ (1+T)*(1+V)-1 := by
  have hym : |y| ≤ 1+V := by
    have h := (abs_sub_abs_le_abs_sub y b).trans hy
    linarith only [h,hb]
  rw [show x*y-a*b=(x-a)*y+a*(y-b) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul hx hym (abs_nonneg y) ((abs_nonneg _).trans hx)
  have h₂ := mul_le_mul ha hy (abs_nonneg (y-b)) zero_le_one
  linarith only [h₁,h₂]

/-- The successor's newly admitted two-cycle product has a strictly
smaller upper cost because its two principal phases sum to the next phase. -/
theorem two_companion_successor_price {u v α θ x y T V : ℝ}
    (hphase : u+v=α+θ) (hs : 0 ≤ sin θ)
    (hx : |x-cos u| ≤ T) (hy : |y-cos v| ≤ V) :
    sin α*x*y ≤ (1+T)*(1+V)-1/4 := by
  have h₀ := two_mul_sin_mul_cos α (α+θ)
  rw [show α-(α+θ) = -θ by ring,sin_neg] at h₀
  have h₁ := congrArg (fun z : ℝ => sin α*z) (two_mul_cos_mul_cos u v)
  rw [hphase] at h₁
  have hc : sin α*cos (u-v) ≤ 1 := (le_abs_self _).trans (by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul (abs_sin_unit α) (abs_cos_unit (u-v)) (abs_nonneg _) zero_le_one)
  have he := product_perturbation hx hy (abs_cos_unit u) (abs_cos_unit v)
  have hm : sin α*(x*y-cos u*cos v) ≤ (1+T)*(1+V)-1 := (le_abs_self _).trans (by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_sin_unit α) (abs_nonneg _)).trans ((one_mul _).le.trans he))
  nlinarith only [hm,hc,h₀,h₁,hs,sin_le_one (α+(α+θ))]

/-- The principal three-factor product is never below minus one eighth. -/
theorem three_principal_product (u v : ℝ) : -(1/8:ℝ) ≤ cos u*cos v*cos (u+v) := by
  let c := cos (u+v)
  let b := cos (u-v)
  have ident : 2*cos u*cos v = b+c := two_mul_cos_mul_cos u v
  have h := congrArg (fun z : ℝ => z*c) ident
  have hb := pow_le_pow_left₀ (abs_nonneg b) (abs_cos_unit (u-v)) 2
  rw [sq_abs,one_pow] at hb
  change -(1/8:ℝ) ≤ cos u*cos v*c
  nlinarith only [h,hb,sq_nonneg (2*c+b)]

/-- Two independent costs for a projected product of three moments. -/
theorem three_companion_loss {x y z u v T V W : ℝ}
    (hx : |x-cos u| ≤ T) (hy : |y-cos v| ≤ V)
    (hz : |z-cos (u+v)| ≤ W) :
    let e := (1/2:ℝ)+T+V+T*V
    (-(min ((2*e+W)^2/8) (1/8+(1+T)*(1+V)*(1+W)-1))) ≤ x*y*z := by
  let c := cos (u+v)
  let E := (1+T)*(1+V)-1
  have hxy : |x*y-cos u*cos v| ≤ E :=
    product_perturbation hx hy (abs_cos_unit _) (abs_cos_unit _)
  have hpr : |cos u*cos v| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_cos_unit _) (abs_cos_unit _) (abs_nonneg _) zero_le_one).trans (one_mul 1).le
  have htriple := product_perturbation hxy hz hpr (abs_cos_unit (u+v))
  have hlow := (abs_le.mp htriple).1
  have hprincipal := three_principal_product u v
  dsimp only
  have both {a b : ℝ} (ha : -a ≤ x*y*z) (hb : -b ≤ x*y*z) : -min a b ≤ x*y*z := by
    rcases le_total a b with h | h
    · simpa only [min_eq_left h] using ha
    · simpa only [min_eq_right h] using hb
  apply both
  · have ident : 2*(x*y)-c = 2*(x*y-cos u*cos v)+cos (u-v) := by
      dsimp only [c]
      linarith only [two_mul_cos_mul_cos u v]
    have hdist : |2*(x*y)-c| ≤ 2*(1/2+T+V+T*V) := by
      rw [ident]
      have ht := abs_add_le (2*(x*y-cos u*cos v)) (cos (u-v))
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
      dsimp only [E] at hxy
      linarith only [ht,hxy,abs_cos_unit (u-v)]
    have hsep : |2*(x*y)-z| ≤ 2*(1/2+T+V+T*V)+W :=
      (abs_sub_le _ c _).trans (add_le_add hdist (by rwa [abs_sub_comm c z]))
    have hs := pow_le_pow_left₀ (abs_nonneg _) hsep 2
    rw [sq_abs] at hs
    nlinarith only [hs,sq_nonneg (2*(x*y)+z)]
  · dsimp only [E] at hlow
    nlinarith only [hlow,hprincipal]

#print axioms three_companion_loss
#print axioms two_companion_successor_price
#print axioms three_principal_product
end OpenMathResearch.LongCycleExcedances
