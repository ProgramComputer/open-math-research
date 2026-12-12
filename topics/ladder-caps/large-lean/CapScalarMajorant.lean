import CapCubic
import CapRootProduct
import CapScalarChecks
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Positivity

open Set

noncomputable section

namespace CapScalarMajorant

open CapScalarChecks (middleExponent lastExponent rightExponent)

def a1 (x : ℝ) : ℝ := 1+x/8

def a2 (x : ℝ) : ℝ := 1+x/3

def a3 (x : ℝ) : ℝ := 1+9*x/16

def lhs (x : ℝ) : ℝ := (1-x)^10 * a1 x ^ middleExponent.val * a3 x ^ lastExponent.val

def rhs (x : ℝ) : ℝ := (69/50 : ℝ)^20 * a2 x ^ rightExponent.val

def ratio (x : ℝ) : ℝ := rhs x / lhs x

private theorem a1_pos {x : ℝ} (hx : 0 ≤ x) : 0 < a1 x := by
  unfold a1
  linarith

private theorem a2_pos {x : ℝ} (hx : 0 ≤ x) : 0 < a2 x := by
  unfold a2
  linarith

private theorem a3_pos {x : ℝ} (hx : 0 ≤ x) : 0 < a3 x := by
  unfold a3
  linarith

private theorem lhs_pos {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) : 0 < lhs x := by
  exact mul_pos (mul_pos (pow_pos (sub_pos.mpr hx1) _) (pow_pos (a1_pos hx) _))
    (pow_pos (a3_pos hx) _)

private theorem ratio_pos {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) : 0 < ratio x := by
  exact div_pos (mul_pos (pow_pos (by norm_num) _) (pow_pos (a2_pos hx) _)) (lhs_pos hx hx1)

private def denom (x : ℝ) : ℝ := 192*(1-x)*a1 x*a2 x*a3 x

private theorem denom_pos {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) : 0 < denom x :=
  mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx1))
    (a1_pos hx)) (a2_pos hx)) (a3_pos hx)

private theorem power_deriv {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x)
    (hf : f x ≠ 0) (n : ℕ) :
    HasDerivAt (fun y => f y ^ n) (f x ^ n * (n*d/f x)) x := by
  cases n with
  | zero => simpa using (hasDerivAt_const x (1 : ℝ))
  | succ n =>
    convert h.fun_pow (n+1) using 1 <;> try rfl
    rw [pow_succ]
    simp only [Nat.add_sub_cancel]
    field_simp

private theorem product_deriv {f g : ℝ → ℝ} {x a b : ℝ}
    (hf : HasDerivAt f (f x*a) x) (hg : HasDerivAt g (g x*b) x) :
    HasDerivAt (fun y => f y*g y) ((f x*g x)*(a+b)) x := by
  convert hf.fun_mul hg using 1 <;> try rfl
  ring

private theorem quotient_deriv {f g : ℝ → ℝ} {x a b : ℝ}
    (hf : HasDerivAt f (f x*a) x) (hg : HasDerivAt g (g x*b) x)
    (hg0 : g x ≠ 0) :
    HasDerivAt (fun y => f y/g y) (f x/g x*(a-b)) x := by
  convert hf.fun_div hg hg0 using 1 <;> try rfl
  field_simp

private def rate (x : ℝ) : ℝ :=
  (0+(rightExponent.val : ℝ)*(1/3)/a2 x) -
    ((10*(-1)/(1-x)+(middleExponent.val : ℝ)*(1/8)/a1 x)+(lastExponent.val : ℝ)*(9/16)/a3 x)

private theorem rate_eq {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    rate x = CapCubic.cubic x / denom x := by
  have h0 := (sub_pos.mpr hx1).ne'
  have h1 := (a1_pos hx).ne'
  have h2 := (a2_pos hx).ne'
  have h3 := (a3_pos hx).ne'
  unfold rate denom
  rw [middleExponent.property, lastExponent.property, rightExponent.property]
  field_simp
  unfold a1 a2 a3 CapCubic.cubic
  ring

private theorem ratio_deriv {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    HasDerivAt ratio (ratio x * (CapCubic.cubic x / denom x)) x := by
  have h0 : HasDerivAt (fun y : ℝ => 1-y) (-1) x := by
    convert ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) using 1 <;> first | rfl | norm_num
  have h1 : HasDerivAt a1 (1/8) x := by
    convert ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).div_const 8)) using 1 <;> first | rfl | norm_num
  have h2 : HasDerivAt a2 (1/3) x := by
    convert ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).div_const 3)) using 1 <;> first | rfl | norm_num
  have h3 : HasDerivAt a3 (9/16) x := by
    convert ((hasDerivAt_const x (1 : ℝ)).add (((hasDerivAt_id x).const_mul 9).div_const 16)) using 1 <;> first | rfl | norm_num
  have hn : HasDerivAt (fun _ : ℝ => (69/50 : ℝ)^20) ((69/50 : ℝ)^20*0) x := by
    simpa only [mul_zero] using hasDerivAt_const x ((69/50 : ℝ)^20)
  have hu := product_deriv hn (power_deriv h2 (a2_pos hx).ne' rightExponent.val)
  have hv := product_deriv
    (product_deriv (power_deriv h0 (sub_pos.mpr hx1).ne' 10)
      (power_deriv h1 (a1_pos hx).ne' middleExponent.val))
    (power_deriv h3 (a3_pos hx).ne' lastExponent.val)
  rw [← rate_eq hx hx1]
  exact quotient_deriv hu hv (lhs_pos hx hx1).ne'

private theorem antitone_ratio {s : Set ℝ} (hc : Convex ℝ s)
    (hs : s ⊆ Ico (0 : ℝ) 1) (hsgn : ∀ x ∈ s, CapCubic.cubic x ≤ 0) :
    AntitoneOn ratio s := by
  apply antitoneOn_of_deriv_nonpos hc
  · intro x hx
    exact (ratio_deriv (hs hx).1 (hs hx).2).continuousAt.continuousWithinAt
  · intro x hx
    have hm := hs (interior_subset hx)
    exact (ratio_deriv hm.1 hm.2).differentiableAt.differentiableWithinAt
  · intro x hx
    have hxs := interior_subset hx
    have hm := hs hxs
    rw [(ratio_deriv hm.1 hm.2).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (ratio_pos hm.1 hm.2).le
      (div_nonpos_of_nonpos_of_nonneg (hsgn x hxs) (denom_pos hm.1 hm.2).le)

private theorem monotone_ratio {s : Set ℝ} (hc : Convex ℝ s)
    (hs : s ⊆ Ico (0 : ℝ) 1) (hsgn : ∀ x ∈ s, 0 ≤ CapCubic.cubic x) :
    MonotoneOn ratio s := by
  apply monotoneOn_of_deriv_nonneg hc
  · intro x hx
    exact (ratio_deriv (hs hx).1 (hs hx).2).continuousAt.continuousWithinAt
  · intro x hx
    have hm := hs (interior_subset hx)
    exact (ratio_deriv hm.1 hm.2).differentiableAt.differentiableWithinAt
  · intro x hx
    have hxs := interior_subset hx
    have hm := hs hxs
    rw [(ratio_deriv hm.1 hm.2).deriv]
    exact mul_nonneg (ratio_pos hm.1 hm.2).le
      (div_nonneg (hsgn x hxs) (denom_pos hm.1 hm.2).le)

private theorem minimum_bracket {a b x : ℝ} (ha : 0 ≤ a) (hb : b < 1)
    (hax : a ≤ x) (hxb : x ≤ b)
    (hbound : (1-a)^10 * a1 b ^ middleExponent.val * a3 b ^ lastExponent.val < rhs a) :
    1 ≤ ratio x := by
  have hx0 := ha.trans hax
  have hx1 := hxb.trans_lt hb
  change 1 ≤ rhs x / lhs x
  apply (le_div_iff₀ (lhs_pos hx0 hx1)).mpr
  rw [one_mul]
  have hp0 : (1-x)^10 ≤ (1-a)^10 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hx1.le) (by linarith) _
  have hp1 : a1 x ^ middleExponent.val ≤ a1 b ^ middleExponent.val :=
    pow_le_pow_left₀ (a1_pos hx0).le (by unfold a1; linarith) _
  have hp3 : a3 x ^ lastExponent.val ≤ a3 b ^ lastExponent.val :=
    pow_le_pow_left₀ (a3_pos hx0).le (by unfold a3; linarith) _
  have hpb := ha.trans (hax.trans hxb)
  calc
    lhs x ≤ (1-a)^10 * a1 b ^ middleExponent.val * a3 b ^ lastExponent.val := by
      unfold lhs
      exact mul_le_mul
        (mul_le_mul hp0 hp1 (pow_nonneg (a1_pos hx0).le _) (pow_nonneg (by linarith) _))
        hp3 (pow_nonneg (a3_pos hx0).le _)
        (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (a1_pos hpb).le _))
    _ ≤ rhs a := hbound.le
    _ ≤ rhs x := by
      unfold rhs
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
      exact pow_le_pow_left₀ (a2_pos ha).le (by unfold a2; linarith) _

/-- The scalar rational majorant required by the evaluation obstruction. -/
theorem scalar_majorant : CapRootProduct.ScalarMajorant := by
  intro x hx0 hx1
  rw [← middleExponent.property, ← lastExponent.property, ← rightExponent.property]
  change lhs x ≤ rhs x
  by_cases hx : x = 1
  · subst x
    have hl : lhs 1 = 0 := by simp [lhs]
    rw [hl]
    exact mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (a2_pos (by norm_num)).le _)
  have hxx := lt_of_le_of_ne hx1 hx
  obtain ⟨a, ha, b, hb, c, hc, hfac⟩ := CapCubic.factored
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have hb0 : 0 ≤ b := by linarith [hb.1]
  have hc0 : 0 ≤ c := by linarith [hc.1]
  have ha1 : a < 1 := by linarith [ha.2]
  have hb1 : b < 1 := by linarith [hb.2]
  have hc1 : c < 1 := by linarith [hc.2]
  have hab : a ≤ b := by linarith [ha.2, hb.1]
  have hbc : b ≤ c := by linarith [hb.2, hc.1]
  have ham : 1 ≤ ratio a :=
    minimum_bracket (by norm_num) (by norm_num) ha.1.le ha.2.le
      CapScalarChecks.minimum_1_real
  have hcm : 1 ≤ ratio c :=
    minimum_bracket (by norm_num) (by norm_num) hc.1.le hc.2.le
      CapScalarChecks.minimum_2_real
  have hmain : 1 ≤ ratio x := by
    by_cases hxa : x ≤ a
    · have hm := antitone_ratio (s := Icc 0 a) (convex_Icc _ _)
        (fun _ hy => ⟨hy.1, hy.2.trans_lt ha1⟩)
        (fun _ hy => CapCubic.nonpos_left hfac hy.2 hab hbc)
      exact ham.trans (hm ⟨hx0, hxa⟩ ⟨ha0, le_rfl⟩ hxa)
    have hax := (lt_of_not_ge hxa).le
    by_cases hxb : x ≤ b
    · have hm := monotone_ratio (s := Icc a b) (convex_Icc _ _)
        (fun _ hy => ⟨ha0.trans hy.1, hy.2.trans_lt hb1⟩)
        (fun _ hy => CapCubic.nonneg_middle_left hfac hy.1 hy.2 hbc)
      exact ham.trans (hm ⟨le_rfl, hab⟩ ⟨hax, hxb⟩ hax)
    have hbx := (lt_of_not_ge hxb).le
    by_cases hxc : x ≤ c
    · have hm := antitone_ratio (s := Icc b c) (convex_Icc _ _)
        (fun _ hy => ⟨hb0.trans hy.1, hy.2.trans_lt hc1⟩)
        (fun _ hy => CapCubic.nonpos_middle_right hfac hab hy.1 hy.2)
      exact hcm.trans (hm ⟨hbx, hxc⟩ ⟨hbc, le_rfl⟩ hxc)
    have hcx := (lt_of_not_ge hxc).le
    have hm := monotone_ratio (s := Ico c 1) (convex_Ico _ _)
      (fun _ hy => ⟨hc0.trans hy.1, hy.2⟩)
      (fun _ hy => CapCubic.nonneg_right hfac hab hbc hy.1)
    exact hcm.trans (hm ⟨le_rfl, hc1⟩ ⟨hcx, hxx⟩ hcx)
  change 1 ≤ rhs x / lhs x at hmain
  simpa only [one_mul] using (le_div_iff₀ (lhs_pos hx0 hxx)).mp hmain

end CapScalarMajorant

#print axioms CapScalarMajorant.scalar_majorant
