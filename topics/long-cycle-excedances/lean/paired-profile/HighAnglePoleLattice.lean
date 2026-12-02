import HighAnglePoleTwelve

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real

private def oddSquare (i : ℕ) : ℝ := 4/(2*(i:ℝ)+3)^2

private theorem odd_square_partial (m : ℕ) : ∑ i ∈ range m, oddSquare i ≤ 1-1/((m:ℝ)+1) := by
  have point (i : ℕ) : oddSquare i ≤ 1/((i:ℝ)+1)-1/((i:ℝ)+2) := by
    have h₁ : 0 < (i:ℝ)+1 := by positivity
    have h₂ : 0 < (i:ℝ)+2 := by positivity
    have h₃ : 0 < (2*(i:ℝ)+3)^2 := by positivity
    rw [oddSquare,div_sub_div _ _ h₁.ne' h₂.ne']
    apply (div_le_div_iff₀ h₃ (mul_pos h₁ h₂)).mpr
    ring_nf
    linarith
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,Nat.cast_succ]
    rw [show (m:ℝ)+1+1 = (m:ℝ)+2 by ring]
    linarith only [ih,point m]

private theorem odd_square_tail_partial (m : ℕ) : ∑ i ∈ range m, oddSquare (i+1) ≤ 5/9 := by
  have h := odd_square_partial (m+1)
  rw [sum_range_succ' oddSquare] at h
  have h₀ : oddSquare 0 = 4/9 := by norm_num [oddSquare]
  rw [h₀] at h
  linarith only [h,show 0 ≤ 1/(((m+1:ℕ):ℝ)+1) by positivity]

private theorem positive_pole_twelfth {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ) (i : ℕ) :
    angularPoleRatio θ ((i+1:ℕ):ℤ)^12 ≤ (169/369:ℝ)^6*(3/(2*(i:ℝ)+3))^6 := by
  have hi₀ : ((i+1:ℕ):ℤ) ≠ 0 := by omega
  have hi₁ : ((i+1:ℕ):ℤ) ≠ -1 := by omega
  have h := pow_le_pow_left₀ (sq_nonneg _) (large_sine_pole_ratio_sq hS _ hi₀ hi₁) 6
  have hden : |2*(((i+1:ℕ):ℤ):ℝ)+1| = 2*(i:ℝ)+3 := by
    rw [abs_of_nonneg (by positivity)]
    push_cast
    ring
  rw [hden,mul_pow,←pow_mul] at h
  norm_num at h ⊢
  exact h

private theorem positive_pole_twelfth_tail {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ) (i : ℕ) :
    angularPoleRatio θ ((i+1+1:ℕ):ℤ)^12 ≤ (169/369:ℝ)^6*(729/2500)*oddSquare (i+1) := by
  have hp : (5:ℝ) ≤ 2*((i+1:ℕ):ℝ)+3 := by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) i]
  have hf : (3:ℝ)/(2*((i+1:ℕ):ℝ)+3) ≤ 3/5 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp
  let x : ℝ := 3/(2*((i+1:ℕ):ℝ)+3)
  have hx : 0 ≤ x := by unfold x; positivity
  have h₄ := pow_le_pow_left₀ hx hf 4
  apply (positive_pole_twelfth hS (i+1)).trans
  change (169/369:ℝ)^6*x^6 ≤ _
  calc
    _ = (169/369:ℝ)^6*(x^4*x^2) := by ring
    _ ≤ (169/369:ℝ)^6*((3/5:ℝ)^4*x^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₄ (by positivity)) (by positivity)
    _ = _ := by unfold x oddSquare; field_simp; ring

private theorem positive_kernel_partial {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ) (m : ℕ) :
    ∑ i ∈ range m, angularPoleRatio θ ((i+1:ℕ):ℤ)^12 ≤ (169/369:ℝ)^6*(1+729/2500*(5/9)) := by
  cases m with
  | zero => simp only [range_zero,sum_empty]; positivity
  | succ m =>
    rw [sum_range_succ' (fun i : ℕ => angularPoleRatio θ ((i+1:ℕ):ℤ)^12)]
    have head := positive_pole_twelfth hS 0
    norm_num at head
    have tail := sum_le_sum (s:=range m) (fun i _ => positive_pole_twelfth_tail hS i)
    rw [←mul_sum] at tail
    have tail' := mul_le_mul_of_nonneg_left (odd_square_tail_partial m)
      (by positivity : 0 ≤ (169/369:ℝ)^6*(729/2500))
    nlinarith only [head,tail,tail']

private def farKernel (θ : ℝ) (q : ℤ) : ℝ :=
  if q = 0 ∨ q = -1 then 0 else angularPoleRatio θ q ^ 12

private theorem far_kernel_reflect (θ : ℝ) (q : ℤ) :
    farKernel θ (-(q+1)) = farKernel θ q := by
  classical
  have he : (-(q+1)=0 ∨ -(q+1)= -1) ↔ (q=0 ∨ q= -1) := by omega
  simp only [farKernel,he]
  split
  · rfl
  have h : angularPoleRatio θ (-(q+1)) ^2 = angularPoleRatio θ q ^2 := by
    rw [angular_pole_ratio_squared,angular_pole_ratio_squared]
    push_cast
    congr 1
    ring
  have h₆ := congrArg (fun x : ℝ => x^6) h
  change (angularPoleRatio θ (-(q+1))^2)^6 = (angularPoleRatio θ q^2)^6 at h₆
  simpa only [←pow_mul,show 2*6=12 by decide] using h₆

/-- The far signed lattice has uniformly small mass at all angles with sine
at least five thirteenths. This bound includes every finite pole window. -/
theorem high_angle_far_twelfth {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ) (A : Finset ℤ)
    (h₀ : 0 ∉ A) (h₁ : -1 ∉ A) :
    (∑ q ∈ A, angularPoleRatio θ q ^12) ≤ 1/45 := by
  let f := farKernel θ
  let tail (i : ℕ) := angularPoleRatio θ ((i+1:ℕ):ℤ)^12
  let cap : ℝ := (169/369:ℝ)^6*(1+729/2500*(5/9))
  have tf : Summable tail := summable_of_sum_range_le (c:=cap) (fun _ => by unfold tail; positivity)
    (positive_kernel_partial hS)
  have te : ∀ i : ℕ, tail i = f ((i+1:ℕ):ℤ) := by
    intro i
    have hq₀ : ((i+1:ℕ):ℤ) ≠ 0 := by omega
    have hq₁ : ((i+1:ℕ):ℤ) ≠ -1 := by omega
    change _ = farKernel θ ((i+1:ℕ):ℤ)
    rw [farKernel,if_neg (not_or_intro hq₀ hq₁)]
  have fp : Summable (fun i : ℕ => f (i:ℤ)) := (summable_nat_add_iff 1).mp (tf.congr te)
  have fn : Summable (fun i : ℕ => f (-((i:ℤ)+1))) := by
    simpa only [f,far_kernel_reflect] using fp
  have hs : 0 < sin θ := by linarith only [hS]
  have hsum : Summable f := Summable.of_nonneg_of_le
    (fun q => by unfold f farKernel; split <;> positivity)
    (fun q => by
      unfold f farKernel
      split
      · exact pow_nonneg (norm_nonneg _) _
      · rfl)
    (summable_paired_pole_power_norm (cos θ) hs.ne' (p:=12) (by decide))
  have hp : (∑' i : ℕ, f (i:ℤ)) ≤ cap := by
    rw [fp.tsum_eq_zero_add]
    simp only [f,Int.natCast_zero,farKernel,true_or,if_true,zero_add]
    change (∑' i : ℕ, f ((i+1:ℕ):ℤ)) ≤ cap
    rw [← tsum_congr te]
    exact Real.tsum_le_of_sum_range_le (fun _ => by unfold tail; positivity) (positive_kernel_partial hS)
  have hn : (∑' i : ℕ, f (-((i:ℤ)+1))) ≤ cap := by
    simpa only [f,far_kernel_reflect] using hp
  have e : ∑ q ∈ A, angularPoleRatio θ q ^12 = ∑ q ∈ A, f q := by
    apply sum_congr rfl
    intro q hq
    have e₀ : q ≠ 0 := fun h => h₀ (h ▸ hq)
    have e₁ : q ≠ -1 := fun h => h₁ (h ▸ hq)
    simp [f,farKernel,e₀,e₁]
  rw [e]
  apply (hsum.sum_le_tsum _ (fun q _ => by unfold f farKernel; split <;> positivity)).trans
  rw [tsum_of_nat_of_neg_add_one fp fn]
  exact (add_le_add hp hn).trans (by unfold cap; norm_num)

theorem high_angle_far_power {k : ℕ} (hk : 13 ≤ k) {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ)
    (A : Finset ℤ) (h₀ : 0 ∉ A) (h₁ : -1 ∉ A) :
    (∑ q ∈ A, angularPoleRatio θ q ^k) ≤ 1/60 := by
  have hp := high_angle_far_twelfth hS A h₀ h₁
  apply (sum_le_sum (g:=fun q => (7/10:ℝ)*angularPoleRatio θ q ^12) ?_).trans
  · rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left hp (by norm_num)).trans (by norm_num)
  · intro q hq
    have e₀ : q ≠ 0 := fun h => h₀ (h ▸ hq)
    have e₁ : q ≠ -1 := fun h => h₁ (h ▸ hq)
    have hr := large_sine_far_pole_ratio hS q e₀ e₁
    have hr₀ : 0 ≤ angularPoleRatio θ q := norm_nonneg _
    have h13 := pow_le_pow_of_le_one hr₀ (hr.trans (by norm_num)) hk
    rw [show (13:ℕ)=12+1 by decide,pow_succ] at h13
    exact h13.trans ((mul_le_mul_of_nonneg_left hr (pow_nonneg hr₀ _)).trans_eq (mul_comm ..))

#print axioms high_angle_far_twelfth
#print axioms high_angle_far_power
end OpenMathResearch.LongCycleExcedances
