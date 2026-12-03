import TwoCycleMomentBounds

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset LongCycleBounds.Band

private theorem lower_size_kernel_budgets :
    (twoCycleBudget 24 false:ℝ) ≤ 7/20 ∧ (twoCycleBudget 24 true:ℝ) ≤ 28/25 ∧
    (twoCycleBudget 27 false:ℝ) ≤ 3/10 ∧ (twoCycleBudget 27 true:ℝ) ≤ 93/100 ∧
    (twoCycleBudget 36 false:ℝ) ≤ 9/50 ∧ (twoCycleBudget 36 true:ℝ) ≤ 14/25 ∧
    (twoCycleBudget 72 true:ℝ) ≤ 9/100 := by
  have cert :
      twoCycleBudget 24 false ≤ 7/20 ∧ twoCycleBudget 24 true ≤ 28/25 ∧
      twoCycleBudget 27 false ≤ 3/10 ∧ twoCycleBudget 27 true ≤ 93/100 ∧
      twoCycleBudget 36 false ≤ 9/50 ∧ twoCycleBudget 36 true ≤ 14/25 ∧
      twoCycleBudget 72 true ≤ 9/100 := by decide +kernel
  obtain ⟨a,b,c,d,e,f,g⟩ := cert
  have lift {x y : ℚ} (h : x ≤ y) : (x:ℝ) ≤ (y:ℝ) := Rat.cast_le.mpr h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using lift a
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using lift b
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using lift c
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using lift d
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using lift e
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using lift f
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using lift g

private theorem reciprocal_weight_budget {a b numerator denominator : ℕ}
    (ha : 0 < a) (hd : 0 < denominator) (h : denominator*(b+1-a) ≤ numerator*a) :
    ∑ j ∈ Icc a b, (1/(j:ℝ)) ≤ (numerator:ℝ)/denominator := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hd' : 0 < (denominator:ℝ) := by exact_mod_cast hd
  calc
    _ ≤ ∑ _j ∈ Icc a b, 1/(a:ℝ) := by
      apply sum_le_sum
      intro j hj
      exact one_div_le_one_div_of_le ha' (by exact_mod_cast (mem_Icc.mp hj).1)
    _ = (((b+1-a:ℕ):ℝ)/(a:ℝ)) := by simp [Nat.card_Icc,div_eq_mul_inv]
    _ ≤ _ := (div_le_div_iff₀ ha' hd').mpr (by
      rw [mul_comm _ (denominator:ℝ)]
      exact_mod_cast h)

private theorem weighted_companion_lower (I : Finset ℕ) (a b c : ℕ → ℝ)
    {T V W : ℝ} (hpos : ∀ j ∈ I, 0 < j) (hw : ∑ j ∈ I, (1/(j:ℝ)) ≤ W)
    (ha : ∀ j ∈ I, |a j-c j| ≤ T) (hb : ∀ j ∈ I, |b j-c j| ≤ V) :
    -((T+V)^2/2)*W ≤ ∑ j ∈ I, (2/(j:ℝ))*a j*b j := by
  have hnonpos : -((T+V)^2/2) ≤ 0 := neg_nonpos.mpr (by positivity)
  calc
    _ ≤ -((T+V)^2/2)*(∑ j ∈ I, (1/(j:ℝ))) := mul_le_mul_of_nonpos_left hw hnonpos
    _ = ∑ j ∈ I, -((T+V)^2/2)*(1/(j:ℝ)) := by rw [mul_sum]
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      have hj' : 0 < (j:ℝ) := by exact_mod_cast hpos j hj
      have h := mul_le_mul_of_nonneg_right (two_cycle_product_lower (ha j hj) (hb j hj))
        (div_nonneg zero_le_one hj'.le)
      convert h using 1 <;> ring

private theorem successor_boundary_budget {α θ c x y B T : ℝ}
    (hS : 0 < sin θ) (hc : 0 < c) (hB : 2/(c*sin θ) ≤ B)
    (hx : |x| ≤ 59/50) (hy : |y| ≤ 1+T) :
    sin α/sin θ*(2/c*x*y) ≤ B*(1+T)*(59/50) := by
  have hsin : |sin α| ≤ 1 := abs_le.mpr ⟨neg_one_le_sin _,sin_le_one _⟩
  have hB' : 0 ≤ B := (by positivity : 0 ≤ 2/(c*sin θ)).trans hB
  have h₁ := mul_le_mul hsin hB (by positivity : 0 ≤ 2/(c*sin θ)) zero_le_one
  have h₂ := mul_le_mul h₁ hx (abs_nonneg x) (mul_nonneg zero_le_one hB')
  have h₃ := mul_le_mul h₂ hy (abs_nonneg y) (by positivity : 0 ≤ 1*B*(59/50))
  calc
    _ ≤ |sin α/sin θ*(2/c*x*y)| := le_abs_self _
    _ = |sin α| * (2/(c*sin θ)) * |x| * |y| := by
      simp only [abs_mul,abs_div,abs_of_pos hS,abs_of_pos hc,abs_of_pos (by norm_num : (0:ℝ)<2)]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ ≤ 1*B*(59/50)*(1+T) := h₃
    _ = _ := by ring

private theorem lower_size_determinant_of_budgets {n k d : ℕ}
    (hn : 144 ≤ n) (hN : n ≤ 192) (hk : 2 ≤ k) (hlo : 2*k ≤ n) (hhi : n+1 < 3*k)
    (hd : 3 ≤ d) (hdegree : 2*d ≤ k)
    {θ T V Wlow Whigh B : ℝ} (hS : 0 < sin θ) (hC : 0 ≤ cos θ)
    (hangle : 6/5 ≤ (n:ℝ)*sin θ^2)
    (hT : (twoCycleBudget d false:ℝ) ≤ T) (hV : (twoCycleBudget d true:ℝ) ≤ V)
    (hwlow : ∑ j ∈ Icc k (n/2), (1/(j:ℝ)) ≤ Wlow)
    (hwhigh : ∑ j ∈ Icc (n/2+1) (n-k), (1/(j:ℝ)) ≤ Whigh)
    (hB : 2/(((n+1-k:ℕ):ℝ)*sin θ) ≤ B)
    (hmargin : 0 < 91/100-((T+14/25)^2/2)*Wlow-((9/50+V)^2/2)*Whigh-B*(1+T)*(59/50)) :
    let r := π/sin θ
    let t := -exp (-(r*cos θ))
    let α := (n:ℝ)*θ
    0 < sin (α+θ)/sin θ*twoCycleNormalizedRow k n r t -
        sin α/sin θ*twoCycleNormalizedRow k (n+1) r t := by
  let r := π/sin θ
  let t := -exp (-(r*cos θ))
  let α := (n:ℝ)*θ
  let M := scaledMoment r t
  let u := sin (α+θ)/sin θ
  let v := sin α/sin θ
  let b := n+1-k
  let C := twoCycleContrast u v M
  let cosine (j : ℕ) := cos ((j:ℝ)*θ)
  obtain ⟨_,_,_,_,h36,h36',h72⟩ := lower_size_kernel_budgets
  have ht : t ≠ 1 := by dsimp only [t]; linarith only [exp_pos (-(r*cos θ))]
  have bounds (m degree : ℕ) (hdegree' : 3 ≤ degree) (hm : 2*degree ≤ m) :
      |M m-cosine m| ≤ (twoCycleBudget degree false:ℝ) ∧
      |C m-cos (α-(m:ℝ)*θ)| ≤ (twoCycleBudget degree true:ℝ) := by
    have hm' : degree*n ≤ 96*m := calc
      _ ≤ degree*192 := Nat.mul_le_mul_left _ hN
      _ = 96*(2*degree) := by omega
      _ ≤ 96*m := Nat.mul_le_mul_left _ hm
    exact two_cycle_moment_bounds hdegree' hm hm' hS hC hangle α
  have hcenter := (bounds n 72 (by decide) (by omega)).2.trans h72
  change |C n-cos (α-α)| ≤ 9/100 at hcenter
  rw [sub_self,cos_zero] at hcenter
  have hcenter' : 91/100 ≤ C n := by linarith only [(abs_le.mp hcenter).1]
  have hreflect {j : ℕ} (hj : j ≤ n) : cos (α-((n-j:ℕ):ℝ)*θ) = cosine j := by
    dsimp only [α,cosine]
    congr 1
    rw [Nat.cast_sub hj]
    ring
  have hlow := weighted_companion_lower (Icc k (n/2)) M (fun j => C (n-j)) cosine
    (fun j hj => by have := (mem_Icc.mp hj).1; omega) hwlow
    (fun j hj => (bounds j d hd (hdegree.trans (mem_Icc.mp hj).1)).1.trans hT)
    (by
      intro j hj
      have hj' := (mem_Icc.mp hj).2
      rw [←hreflect (by omega : j ≤ n)]
      exact (bounds (n-j) 36 (by decide) (by omega)).2.trans h36')
  have hhigh := weighted_companion_lower (Icc (n/2+1) (n-k)) M (fun j => C (n-j)) cosine
    (fun j hj => by have := (mem_Icc.mp hj).1; omega) hwhigh
    (fun j hj => (bounds j 36 (by decide) (by have := (mem_Icc.mp hj).1; omega)).1.trans h36)
    (by
      intro j hj
      have hj' := (mem_Icc.mp hj).2
      rw [←hreflect (by omega : j ≤ n)]
      exact (bounds (n-j) d hd (by omega)).2.trans hV)
  have hK : |M k| ≤ 1+T := by
    have h := (abs_sub_abs_le_abs_sub (M k) (cosine k)).trans ((bounds k d hd hdegree).1.trans hT)
    have hcos : |cosine k| ≤ 1 := abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
    linarith only [h,hcos]
  have hb₀ : 0 < (b:ℝ) := by exact_mod_cast (show 0<b by dsimp only [b]; omega)
  have hb₁ : |M b| ≤ 59/50 := by
    have h := (abs_sub_abs_le_abs_sub (M b) (cosine b)).trans
      ((bounds b 36 (by decide) (by dsimp only [b]; omega)).1.trans h36)
    have hcos : |cosine b| ≤ 1 := abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
    linarith only [h,hcos]
  have hbd := successor_boundary_budget (α:=α) hS hb₀ hB hb₁ hK
  have hpartition : Icc k (n-k) = Icc k (n/2) ∪ Icc (n/2+1) (n-k) := by
    ext j
    simp only [mem_union,mem_Icc]
    omega
  have hdisjoint : Disjoint (Icc k (n/2)) (Icc (n/2+1) (n-k)) := by
    rw [Finset.disjoint_left]
    intro j ha hb
    have h₁ := (mem_Icc.mp ha).2
    have h₂ := (mem_Icc.mp hb).1
    omega
  change 0 < u*twoCycleNormalizedRow k n r t-v*twoCycleNormalizedRow k (n+1) r t
  rw [two_cycle_row_projection hk hlo hhi r t u v ht,hpartition,sum_union hdisjoint]
  change 0 < C n + ((∑ j ∈ Icc k (n/2), (2/(j:ℝ))*M j*C (n-j)) +
    ∑ j ∈ Icc (n/2+1) (n-k), (2/(j:ℝ))*M j*C (n-j)) - v*(2/(b:ℝ)*M b*M k)
  linarith only [hmargin,hcenter',hlow,hhigh,hbd]

/-- The original two-cycle determinant remains positive from old size 144.
Splitting the shared companions at half size allows separate pole budgets. -/
theorem lower_size_two_cycle_determinant {n k : ℕ}
    (hn : 144 ≤ n) (hN : n ≤ 192) (hk : 2 ≤ k) (hlo : 2*k ≤ n) (hhi : n+1 < 3*k)
    {θ : ℝ} (hS : 0 < sin θ) (hC : 0 ≤ cos θ) (hangle : 6/5 ≤ (n:ℝ)*sin θ^2) :
    let r := π/sin θ
    let t := -exp (-(r*cos θ))
    let α := (n:ℝ)*θ
    0 < sin (α+θ)/sin θ*twoCycleNormalizedRow k n r t -
        sin α/sin θ*twoCycleNormalizedRow k (n+1) r t := by
  obtain ⟨h24,h24',h27,h27',_,_,_⟩ := lower_size_kernel_budgets
  let b := n+1-k
  have hb₀ : 0 < (b:ℝ) := by exact_mod_cast (show 0<b by dsimp only [b]; omega)
  have hn' : (144:ℝ) ≤ n := by exact_mod_cast hn
  have hns : 13 ≤ (n:ℝ)*sin θ := by
    apply (sq_le_sq₀ (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hS.le)).mp
    have h := mul_le_mul_of_nonneg_left hangle (Nat.cast_nonneg (α:=ℝ) n)
    nlinarith only [h,hn']
  by_cases hsmall : 8*k ≤ 3*n
  · have h1 : ∑ j ∈ Icc k (n/2), (1/(j:ℝ)) ≤ 1/2 := by
      simpa only [Nat.cast_one,Nat.cast_ofNat] using
        reciprocal_weight_budget (a:=k) (b:=n/2) (numerator:=1) (denominator:=2)
          (by omega) (by decide) (by omega)
    have h2 : ∑ j ∈ Icc (n/2+1) (n-k), (1/(j:ℝ)) ≤ 1/3 := by
      simpa only [Nat.cast_one,Nat.cast_ofNat] using
        reciprocal_weight_budget (a:=n/2+1) (b:=n-k) (numerator:=1) (denominator:=3)
          (by omega) (by decide) (by omega)
    have hb' : (5:ℝ)*(n:ℝ) ≤ 8*(b:ℝ) := by exact_mod_cast (show 5*n ≤ 8*b by dsimp only [b]; omega)
    have hm := mul_le_mul_of_nonneg_right hb' hS.le
    have hden : (65/8:ℝ) ≤ (b:ℝ)*sin θ := by linarith only [hm,hns]
    have hB : 2/((b:ℝ)*sin θ) ≤ 16/65 := by
      apply (div_le_iff₀ (mul_pos hb₀ hS)).mpr
      linarith only [hden]
    exact lower_size_determinant_of_budgets hn hN hk hlo hhi (by decide : 3 ≤ 24) (by omega)
      hS hC hangle h24 h24' h1 h2 hB (by norm_num)
  · have h1 : ∑ j ∈ Icc k (n/2), (1/(j:ℝ)) ≤ 9/25 :=
      reciprocal_weight_budget (a:=k) (b:=n/2) (numerator:=9) (denominator:=25) (by omega) (by decide) (by omega)
    have h2 : ∑ j ∈ Icc (n/2+1) (n-k), (1/(j:ℝ)) ≤ 13/50 :=
      reciprocal_weight_budget (a:=n/2+1) (b:=n-k) (numerator:=13) (denominator:=50) (by omega) (by decide) (by omega)
    have hb' : (n:ℝ) ≤ 2*(b:ℝ) := by exact_mod_cast (show n ≤ 2*b by dsimp only [b]; omega)
    have hm := mul_le_mul_of_nonneg_right hb' hS.le
    have hden : (13/2:ℝ) ≤ (b:ℝ)*sin θ := by linarith only [hm,hns]
    have hB : 2/((b:ℝ)*sin θ) ≤ 4/13 := by
      apply (div_le_iff₀ (mul_pos hb₀ hS)).mpr
      linarith only [hden]
    exact lower_size_determinant_of_budgets hn hN hk hlo hhi (by decide : 3 ≤ 27) (by omega)
      hS hC hangle h27 h27' h1 h2 hB (by norm_num)

#print axioms lower_size_two_cycle_determinant
end OpenMathResearch.LongCycleExcedances
