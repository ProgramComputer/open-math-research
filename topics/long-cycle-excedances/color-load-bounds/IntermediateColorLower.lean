import RepositoryColorAlpha

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles Real Finset OpenMathResearch.LongCycleExcedances
open OpenMathResearch.LongCycleExcedances.ColorAnchor

private theorem intermediate_color_rank {n p : ℕ} (hn : 1000 ≤ n) (hN : n ≤ 10000)
    (hp : 0 < p) (hrank : 400*(p-1)^2 ≤ 49*n) :
    83*p ≤ n ∧ p ≤ 36 := by
  have hq : (400:ℝ)*((p:ℝ)-1)^2 ≤ 49*(n:ℝ) := by
    have hc : (400:ℝ)*((p-1:ℕ):ℝ)^2 ≤ 49*(n:ℝ) := by exact_mod_cast hrank
    simpa only [Nat.cast_sub hp, Nat.cast_one] using hc
  constructor
  · by_cases hsmall : p ≤ 12
    · omega
    · have hp13 : (13:ℝ) ≤ p := by exact_mod_cast (show 13 ≤ p by omega)
      exact_mod_cast (show 83*(p:ℝ) ≤ n by nlinarith only [hq,hp13,sq_nonneg ((p:ℝ)-13)])
  · by_contra! hbad
    have hp37 : (37:ℝ) ≤ p := by exact_mod_cast (show 37 ≤ p by omega)
    have hN' : (n:ℝ) ≤ 10000 := by exact_mod_cast hN
    nlinarith only [hq,hp37,hN',sq_nonneg ((p:ℝ)-37)]

private theorem intermediate_color_decay : exp (-(83/32:ℝ)) < 3/40 := by
  rw [exp_neg, ←one_div, div_lt_iff₀ (exp_pos _)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤83/32) 9
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith

private theorem intermediate_color_marks {r : ℝ} (hr : 0 ≤ r) (hR : r ≤ 3/40)
    {b : ℕ} (hb : 2 ≤ b) :
    (2*(b:ℝ)-1)*((1/(b:ℝ))*(r^b/(1-r))) ≤ 23/2500 := by
  have hb0 : (0:ℝ) < b := by positivity
  have hr1 : 0 < 1-r := by linarith
  rw [show (2*(b:ℝ)-1)*((1/(b:ℝ))*(r^b/(1-r))) =
    ((2*(b:ℝ)-1)/(b:ℝ))*(r^b/(1-r)) by ring]
  by_cases htwo : b=2
  · subst b
    norm_num only [Nat.cast_ofNat]
    have hp := pow_le_pow_left₀ hr hR 2
    have hm : r^2/(1-r) ≤ (3/40:ℝ)^2/(1-3/40) :=
      (div_le_div_of_nonneg_right hp hr1.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
    nlinarith only [hm]
  · have h3 : 3 ≤ b := by omega
    have hp : r^b ≤ (3/40:ℝ)^3 := by
      rw [show b=3+(b-3) by omega,pow_add]
      exact (mul_le_of_le_one_right (pow_nonneg hr _) (pow_le_one₀ hr (by linarith))).trans
        (pow_le_pow_left₀ hr hR 3)
    have hm : r^b/(1-r) ≤ (3/40:ℝ)^3/(1-3/40) :=
      (div_le_div_of_nonneg_right hp hr1.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
    have hd : (2*(b:ℝ)-1)/(b:ℝ) ≤ 2 := (div_le_iff₀ hb0).2 (by linarith)
    have ht := mul_le_mul hd hm (div_nonneg (pow_nonneg hr _) hr1.le)
      (by norm_num : (0:ℝ) ≤ 2)
    exact ht.trans (by norm_num)

private theorem intermediate_color_transform_loss {n p k : ℕ} (hn : 0 < n)
    (hN : n ≤ 10000) (hp : 0 < p) (hmin : 83*p ≤ n) (hk : 2 ≤ k)
    {d : ℝ} (hd : 0 ≤ d) (hD : d ≤ 72) :
    d*(realCount n p k/(p:ℝ)^n-(enumerator n k).coeff p/(p:ℝ)^n) ≤ 1/1000000 := by
  have hp0 : (0:ℝ) < p := by positivity
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hμ : (83:ℝ) ≤ (n:ℝ)/p := (le_div_iff₀ hp0).2 (by exact_mod_cast hmin)
  have hbase : (1:ℝ)-1/(p:ℝ) ≤ exp (-(1/(p:ℝ))) := by
    linarith only [add_one_le_exp (-(1/(p:ℝ)))]
  have hbase0 : 0 ≤ 1-1/(p:ℝ) := sub_nonneg.mpr ((div_le_one hp0).2 hp1)
  have he : (1-1/(p:ℝ))^n ≤ exp (-((n:ℝ)/p)) := by
    calc
      _ ≤ (exp (-(1/(p:ℝ))))^n :=
        pow_le_pow_left₀ hbase0 hbase n
      _ = _ := by rw [←exp_nat_mul]; congr 1; ring
  have hE : (2:ℝ)^50 ≤ exp ((n:ℝ)/p) := by
    have h2 : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    calc
      _ ≤ (exp 1)^50 := pow_le_pow_left₀ (by norm_num) h2 50
      _ = exp 50 := by rw [←exp_nat_mul]; norm_num
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have hb : exp (-((n:ℝ)/p)) ≤ (1:ℝ)/2^50 := by
    rw [exp_neg, one_div]
    exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr hE
  have hN' : (n:ℝ) ≤ 10000 := by exact_mod_cast hN
  have hgap := (original_color_acceptance_error hn hp hk).2
  rw [sub_div] at hgap
  calc
    _ ≤ d*(2*((n:ℝ)*(1-1/(p:ℝ))^n)) := mul_le_mul_of_nonneg_left hgap hd
    _ ≤ 72*(2*(10000*((1:ℝ)/2^50))) := by
      have hp' := pow_nonneg hbase0 n
      have hprod := mul_le_mul hN' (he.trans hb) hp' (by norm_num : (0:ℝ) ≤ 10000)
      exact mul_le_mul hD (mul_le_mul_of_nonneg_left hprod (by norm_num))
        (by positivity) (by norm_num)
    _ ≤ _ := by norm_num

/-- Uniform lower bound for actual exterior coefficients down to size 1000.
The rank condition comes from p ≤ floor(7 sqrt(n)/20)+1. -/
theorem original_intermediate_front_alpha_lower_from_two {n p k : ℕ}
    (hn : 1000 ≤ n) (hN : n ≤ 10000) (hp : 0 < p)
    (hlo : 2*k ≤ n) (hhi : n ≤ 21*k) (hrank : 400*(p-1)^2 ≤ 49*n) :
    let a : ℝ := (k:ℝ)*p/n
    99/(100*(1+(8/3:ℝ)*a)) ≤ (enumerator n k).coeff p/(p:ℝ)^n := by
  let a : ℝ := (k:ℝ)*p/n
  let f : ℝ := realCount n p k/(p:ℝ)^n
  let α : ℝ := (enumerator n k).coeff p/(p:ℝ)^n
  have hn0 : 0 < n := by omega
  have hk : 2 ≤ k := by omega
  have hkn : k ≤ n := by omega
  have hnpos : (0:ℝ) < n := by positivity
  have hap : 0 < a := by dsimp [a]; positivity
  have hnorm : 0 < 100*(1+(8/3:ℝ)*a) := by positivity
  change 99/(100*(1+(8/3:ℝ)*a)) ≤ α
  by_cases hone : p=1
  · subst p
    have hα : α=1 := by simp [α,original_front_alpha_one hn0 hk hkn]
    rw [hα]
    exact (div_le_one hnorm).mpr (by nlinarith only [hap])
  obtain ⟨hmin,hP⟩ := intermediate_color_rank hn hN hp hrank
  let b : ℕ := ⌈(4/3:ℝ)*a⌉₊
  let d : ℝ := 2*(b:ℝ)-1
  let r := exp (-(n:ℝ)/(32*(p:ℝ)))
  have hb : 0 < b := by
    by_contra! hb
    exact (not_le_of_gt (show 0 < (4/3:ℝ)*a by positivity))
      (Nat.ceil_eq_zero.mp (by omega))
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hd : 0 < d := by dsimp [d]; linarith
  have hble : b ≤ p := by
    apply Nat.ceil_le.mpr
    have hk' : 2*(k:ℝ) ≤ n := by exact_mod_cast hlo
    have hh := mul_le_mul_of_nonneg_right hk' (show (0:ℝ) ≤ p by positivity)
    change (4/3:ℝ)*((k:ℝ)*p/n) ≤ (p:ℝ)
    rw [←mul_div_assoc]
    have hkp : 0 ≤ (k:ℝ)*(p:ℝ) := by positivity
    exact (div_le_iff₀ hnpos).mpr (by nlinarith only [hh,hkp])
  have hmean (j : ℕ) (hbj : b ≤ j) (_ : j ≤ p) :
      (k:ℝ) ≤ 3*(n:ℝ)*((j:ℝ)/p)/4 := by
    have hj : (b:ℝ) ≤ j := by exact_mod_cast hbj
    have hc : (4/3:ℝ)*a ≤ j := (Nat.le_ceil _).trans hj
    dsimp [a] at hc
    rw [←mul_div_assoc, div_le_iff₀ hnpos] at hc
    rw [←mul_div_assoc, div_div, le_div_iff₀ (by positivity : (0:ℝ) < p*4)]
    nlinarith only [hc]
  have hr : 0 < r := exp_pos _
  have hR : r ≤ 3/40 := by
    apply le_trans (exp_le_exp.mpr ?_) intermediate_color_decay.le
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 32*p)).2
    have hmin' : 83*(p:ℝ) ≤ n := by exact_mod_cast hmin
    linarith only [hmin']
  have hcomparison := (actual_color_probability_comparison n p k b hp).1
  rw [accepted_probability_eq_realCount] at hcomparison
  change _ ≤ f at hcomparison
  have hmarks := color_long_load_budget_from_cutoff n p k b hp hn0 hb hmean
  have hscaled : d*(f-α) ≤ 1/1000000 :=
    intermediate_color_transform_loss hn0 hN hp hmin hk hd.le (by
      have hb' : (b:ℝ) ≤ 36 := by exact_mod_cast (hble.trans hP)
      dsimp [d]; linarith)
  by_cases hOne : b=1
  · have hmass :
        (Nat.card (BaselinePairs n p b):ℝ)/((p.factorial:ℝ)*(p:ℝ)^n)=1 := by
      rw [hOne,baselinePairs_probability hp,originalProbability_one]
    have hm : expectedColorMarks n p (fun j i => b ≤ j ∧ i < k) ≤ 3/37 := by
      have hz : r/(1-r) ≤ (3:ℝ)/37 :=
        (div_le_iff₀ (by linarith : 0 < 1-r)).mpr (by linarith only [hR])
      have he : expectedColorMarks n p (fun j i => b ≤ j ∧ i < k) ≤ r/(1-r) := by
        simpa only [hOne,Nat.cast_one,one_div_one,pow_one,one_mul] using hmarks
      exact he.trans hz
    have hα : (9/10:ℝ) < α := by
      rw [hmass] at hcomparison
      have hd1 : d=1 := by norm_num [d,hOne]
      rw [hd1,one_mul] at hscaled
      nlinarith only [hcomparison,hm,hscaled]
    have hlarge : (2/21:ℝ) ≤ a := by
      have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
      have hhi' : (n:ℝ) ≤ 21*k := by exact_mod_cast hhi
      apply (le_div_iff₀ hnpos).mpr
      nlinarith only [hhi',mul_nonneg (show (0:ℝ) ≤ k by positivity) (sub_nonneg.mpr hp2)]
    apply le_trans _ hα.le
    apply (div_le_iff₀ hnorm).mpr
    nlinarith only [hlarge]
  · have hmass := (baselinePairs_probability_bounds (n:=n) hb hble).1
    have hm : d * expectedColorMarks n p (fun j i => b ≤ j ∧ i < k) ≤ 23/2500 :=
      (mul_le_mul_of_nonneg_left hmarks hd.le).trans
        (intermediate_color_marks hr.le hR (show 2 ≤ b by omega))
    have hf : 1-23/2500 ≤ d*f := by
      have hbmass := mul_le_mul_of_nonneg_left hmass hd.le
      have hcomp := mul_le_mul_of_nonneg_left hcomparison hd.le
      change d*(1/d) ≤ _ at hbmass
      have hcancel : d*(1/d)=1 := by field_simp [hd.ne']
      rw [hcancel] at hbmass
      nlinarith only [hbmass,hcomp,hm]
    have hα : (99/100:ℝ) ≤ d*α := by nlinarith only [hf,hscaled]
    have ha0 : 0 ≤ α := by
      exact nonneg_of_mul_nonneg_right ((by norm_num : (0:ℝ) ≤ 99/100).trans hα) hd
    have hden : d ≤ 1+(8/3:ℝ)*a := by
      have hceil := Nat.ceil_lt_add_one (show 0 ≤ (4/3:ℝ)*a by positivity)
      dsimp only [d,b]; linarith only [hceil]
    apply (div_le_iff₀ hnorm).mpr
    have h := hα.trans (mul_le_mul_of_nonneg_right hden ha0)
    nlinarith only [h]

/-- The same bound in the floor-rank form used at the exterior join. -/
theorem original_intermediate_front_alpha_lower_at_rank_from_two {n p k : ℕ}
    (hn : 1000 ≤ n) (hN : n ≤ 10000) (hp : 0 < p)
    (hlo : 2*k ≤ n) (hhi : n ≤ 21*k)
    (hrank : p ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊+1) :
    let a : ℝ := (k:ℝ)*p/n
    99/(100*(1+(8/3:ℝ)*a)) ≤ (enumerator n k).coeff p/(p:ℝ)^n := by
  apply original_intermediate_front_alpha_lower_from_two hn hN hp hlo hhi
  have hc : ((p-1:ℕ):ℝ) ≤ (⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊:ℕ) := by
    exact_mod_cast (show p-1 ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊ by omega)
  have hf : ((⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊:ℕ):ℝ) ≤ (7/20:ℝ)*sqrt (n:ℝ) :=
    Nat.floor_le (by positivity)
  have hs := pow_le_pow_left₀ (show (0:ℝ) ≤ ((p-1:ℕ):ℝ) by positivity) (hc.trans hf) 2
  have hz := sq_sqrt (show (0:ℝ) ≤ n by positivity)
  exact_mod_cast (show (400:ℝ)*((p-1:ℕ):ℝ)^2 ≤ 49*(n:ℝ) by nlinarith only [hs,hz])

/-- The original bounded-aspect interface. -/
theorem original_intermediate_front_alpha_lower {n p k : ℕ}
    (hn : 1000 ≤ n) (hN : n ≤ 10000) (hp : 0 < p)
    (hlo : 4*k ≤ n) (hhi : n ≤ 21*k) (hrank : 400*(p-1)^2 ≤ 49*n) :
    let a : ℝ := (k:ℝ)*p/n
    99/(100*(1+(8/3:ℝ)*a)) ≤ (enumerator n k).coeff p/(p:ℝ)^n :=
  original_intermediate_front_alpha_lower_from_two hn hN hp (by omega) hhi hrank

/-- The original bounded-aspect floor-rank interface. -/
theorem original_intermediate_front_alpha_lower_at_rank {n p k : ℕ}
    (hn : 1000 ≤ n) (hN : n ≤ 10000) (hp : 0 < p)
    (hlo : 4*k ≤ n) (hhi : n ≤ 21*k)
    (hrank : p ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊+1) :
    let a : ℝ := (k:ℝ)*p/n
    99/(100*(1+(8/3:ℝ)*a)) ≤ (enumerator n k).coeff p/(p:ℝ)^n :=
  original_intermediate_front_alpha_lower_at_rank_from_two hn hN hp (by omega) hhi hrank

#print axioms original_intermediate_front_alpha_lower_from_two
#print axioms original_intermediate_front_alpha_lower_at_rank_from_two
#print axioms original_intermediate_front_alpha_lower
#print axioms original_intermediate_front_alpha_lower_at_rank
end RepositoryQuotientAudit
