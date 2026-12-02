import FrontFiniteSums

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Polynomial Set

/-- Remove the central pair of monomials, retaining all other coefficients. -/
def withoutWindowPair (P : ℝ[X]) (h : ℕ) : ℝ[X] :=
  P-C (P.coeff h)*X^h-C (P.coeff (h+1))*X^(h+1)

theorem withoutWindowPair_coeff (P : ℝ[X]) (h j : ℕ) :
    (withoutWindowPair P h).coeff j = P.coeff j -
      (if j=h then P.coeff h else 0) - (if j=h+1 then P.coeff (h+1) else 0) := by
  simp only [withoutWindowPair,coeff_sub,coeff_C_mul_X_pow,eq_comm]

private theorem window_pair_eval (P : ℝ[X]) (h : ℕ) (w : ℝ) :
    (-1:ℝ)^h*P.eval (-w)-(P.coeff h-w*P.coeff (h+1))*w^h =
      (-1:ℝ)^h*(withoutWindowPair P h).eval (-w) := by
  have hs : (-1:ℝ)^h*(-w)^h=w^h := by rw [←mul_pow]; simp
  simp only [withoutWindowPair,eval_sub,eval_mul,eval_C,eval_pow,eval_X,pow_succ (-w)]
  linear_combination (P.coeff h-w*P.coeff (h+1))*hs

private theorem signed_window_error (P : ℝ[X]) {h : ℕ} {L U w : ℝ}
    (hL : 0 < L) (hw : w ∈ Icc L U) :
    |(-1:ℝ)^h*P.eval (-w)-(P.coeff h-w*P.coeff (h+1))*w^h| ≤
      frontCoefficientNorm (withoutWindowPair P h) h L U*w^h := by
  rw [window_pair_eval,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact front_coefficient_bound _ hL hw.1 hw.2

/-- A directional comparison at the two central coefficients gives the sign
of the successor at an actual old root. The subtracted scalar multiple hP
vanishes at the same root. -/
theorem signed_root_in_window_of_margin (P Q : ℝ[X]) {h : ℕ} {a u nearBudget tailBudget : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hc : P.coeff h=a) (hb : u*P.coeff (h+1)=a)
    (ho : frontCoefficientNorm (withoutWindowPair P h) h (17/20*u) (23/20*u) < 3/20*a)
    (hs₀ : (Q-C (h:ℝ)*P).coeff h ≤ nearBudget*a)
    (hs₁ : (999/1000)*a ≤ u*(Q-C (h:ℝ)*P).coeff (h+1))
    (hs : frontCoefficientNorm (withoutWindowPair (Q-C (h:ℝ)*P) h) h
      (17/20*u) (23/20*u) < tailBudget*a)
    (hbudget : nearBudget + tailBudget < (17/20)*(999/1000)) :
    ∃ w ∈ Ioo (17/20*u) (23/20*u), P.eval (-w) = 0 ∧
      0 < (-1:ℝ)^(h+1)*Q.eval (-w) := by
  let S := Q-C (h:ℝ)*P
  let L := (17/20:ℝ)*u
  let U := (23/20:ℝ)*u
  let F (w : ℝ) := (-1:ℝ)^h*P.eval (-w)
  have hL : 0<L := by dsimp [L]; positivity
  have hLU : L<U := by dsimp [L,U]; linarith
  have old (v : ℝ) (hv : v ∈ Icc L U) :
      |F v-(a-v*P.coeff (h+1))*v^h| < (3/20*a)*v^h := by
    have e := signed_window_error (h:=h) P hL hv
    rw [hc] at e
    exact e.trans_lt (mul_lt_mul_of_pos_right ho (pow_pos (hL.trans_le hv.1) _))
  have left : 0 < F L := by
    have e : a-L*P.coeff (h+1)=(3/20)*a := by dsimp only [L]; linarith only [hb]
    have low := (abs_lt.mp (old L ⟨le_rfl,hLU.le⟩)).1
    rw [e] at low
    linarith only [low]
  have right : F U < 0 := by
    have e : a-U*P.coeff (h+1)=-(3/20)*a := by dsimp only [U]; linarith only [hb]
    have hi := (abs_lt.mp (old U ⟨hLU.le,le_rfl⟩)).2
    rw [e] at hi
    linarith only [hi]
  have cont : ContinuousOn F (Icc L U) :=
    (continuous_const.mul (P.continuous.comp continuous_neg)).continuousOn
  obtain ⟨w,hw,hz⟩ := intermediate_value_Icc' hLU.le cont
    (show (0:ℝ) ∈ Icc (F U) (F L) from ⟨right.le,left.le⟩)
  have hzero : P.eval (-w)=0 := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by norm_num))
  have interior : w ∈ Ioo L U := ⟨lt_of_le_of_ne hw.1 (fun e => by subst w; linarith),
    lt_of_le_of_ne hw.2 (fun e => by subst w; linarith)⟩
  have wp : 0 < w^h := pow_pos (hL.trans_le hw.1) _
  change S.coeff h ≤ nearBudget*a at hs₀
  change (999/1000)*a ≤ u*S.coeff (h+1) at hs₁
  have sb : 0 ≤ S.coeff (h+1) :=
    nonneg_of_mul_nonneg_right ((by positivity : (0:ℝ) ≤ 999/1000*a).trans hs₁) hu
  have cp := mul_le_mul_of_nonneg_right hw.1 sb
  change (17/20*u)*S.coeff (h+1) ≤ _ at cp
  have margin : S.coeff h-w*S.coeff (h+1)+tailBudget*a < 0 := by
    linarith only [hs₀,hs₁,cp,mul_lt_mul_of_pos_right hbudget ha]
  have err := (signed_window_error S hL hw).trans_lt (mul_lt_mul_of_pos_right hs wp)
  have upper := (abs_lt.mp err).2
  have neg : (-1:ℝ)^h*S.eval (-w)<0 := by
    linarith only [upper,mul_neg_of_neg_of_pos margin wp]
  have same : S.eval (-w)=Q.eval (-w) := by
    simp only [S,eval_sub,eval_mul,eval_C,hzero,mul_zero,sub_zero]
  rw [same] at neg
  refine ⟨w,interior,hzero,?_⟩
  rw [pow_succ]
  linarith only [neg]

#print axioms withoutWindowPair_coeff
theorem signed_root_in_intermediate_window (P Q : ℝ[X]) {h : ℕ} {a u : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hc : P.coeff h=a) (hb : u*P.coeff (h+1)=a)
    (ho : frontCoefficientNorm (withoutWindowPair P h) h (17/20*u) (23/20*u) < 3/20*a)
    (hs₀ : (Q-C (h:ℝ)*P).coeff h ≤ (46/100)*a)
    (hs₁ : (999/1000)*a ≤ u*(Q-C (h:ℝ)*P).coeff (h+1))
    (hs : frontCoefficientNorm (withoutWindowPair (Q-C (h:ℝ)*P) h) h
      (17/20*u) (23/20*u) < 19/50*a) :
    ∃ w ∈ Ioo (17/20*u) (23/20*u), P.eval (-w) = 0 ∧
      0 < (-1:ℝ)^(h+1)*Q.eval (-w) :=
  signed_root_in_window_of_margin P Q ha hu hc hb ho hs₀ hs₁ hs (by norm_num)

#print axioms signed_root_in_window_of_margin
#print axioms signed_root_in_intermediate_window
end OpenMathResearch.LongCycleExcedances
