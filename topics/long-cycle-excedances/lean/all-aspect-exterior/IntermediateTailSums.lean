import IntermediateSignedWindow

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Polynomial Set

/-- The first omitted monomial has its own estimate. Later monomials have
a polynomial factor and the same geometric decay in their rank distance. -/
def windowTail (first c : ℝ) (d l : ℕ) : ℝ :=
  (if l=1 then first else c*((l:ℝ)+1)^d)*(1/125)^l

def windowTailBounds (P : ℝ[X]) (h : ℕ) (L U a b₀ b₁ c : ℝ) (d : ℕ) : Prop :=
  (∀ j < h, |P.coeff j| * frontCoefficientWeight h L U j ≤ a*windowTail b₀ c d (h-j)) ∧
  (∀ j, h+1 < j → |P.coeff j| * frontCoefficientWeight h L U j ≤ a*windowTail b₁ c d (j-(h+1)))

private theorem linear_majorant {l : ℕ} (hl : 2 ≤ l) {b : ℝ} (hb : 6 ≤ b) :
    6*((l:ℝ)+1) ≤ b/4*4^l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num; linarith only [hb]
  | succ m hm ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,Nat.cast_nonneg (α:=ℝ) m]

private theorem quadratic_majorant {l : ℕ} (hl : 2 ≤ l) :
    24*((l:ℝ)+1)^2 ≤ (13/18)*18^l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Nat.cast_succ,pow_succ (18:ℝ)]
    nlinarith only [ih,Nat.cast_nonneg (α:=ℝ) m,sq_nonneg (m:ℝ)]

private theorem window_linear_geometric {l : ℕ} (hl : 0 < l) {b : ℝ} (hb : 6 ≤ b) :
    windowTail b 6 1 l ≤ b/4*(4/125)^l := by
  rcases eq_or_lt_of_le (show 1≤l by omega) with he|he
  · subst l; simp [windowTail]; linarith
  · have h := mul_le_mul_of_nonneg_right (linear_majorant (by omega : 2 ≤ l) hb)
      (by positivity : (0:ℝ) ≤ (1/125)^l)
    simpa only [windowTail,if_neg (by omega : l ≠ 1),pow_one,
      show (4/125:ℝ)=4*(1/125) by norm_num,mul_pow,mul_assoc] using h

private theorem window_quadratic_geometric {l : ℕ} (hl : 0 < l) :
    windowTail 13 24 2 l ≤ (13/18)*(18/125)^l := by
  rcases eq_or_lt_of_le (show 1≤l by omega) with he|he
  · subst l; norm_num [windowTail]
  · have h := mul_le_mul_of_nonneg_right (quadratic_majorant (by omega : 2 ≤ l))
      (by positivity : (0:ℝ) ≤ (1/125)^l)
    simpa only [windowTail,if_neg (by omega : l ≠ 1),
      show (18/125:ℝ)=18*(1/125) by norm_num,mul_pow,mul_assoc] using h

private theorem window_norm_of_linear_bounds (P : ℝ[X]) {h : ℕ} {L U a : ℝ} (ha : 0 < a)
    (bounds : windowTailBounds P h L U a 11 6 6 1) :
    frontCoefficientNorm (withoutWindowPair P h) h L U < (3/20)*a := by
  have e := front_norm_of_two_geometric_tails (withoutWindowPair P h) (h:=h) (L:=L) (U:=U)
    (C₀:=a*(11/4)) (C₁:=a*(6/4)) (ρ:=4/125) (by norm_num) (by norm_num)
    (by positivity) (by positivity)
    (by simp [withoutWindowPair_coeff]) (by simp [withoutWindowPair_coeff])
    (by
      intro j hj
      rw [withoutWindowPair_coeff,if_neg (by omega),if_neg (by omega),sub_zero,sub_zero]
      exact (bounds.1 j hj).trans (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
          (window_linear_geometric (by omega : 0<h-j) (by norm_num : (6:ℝ) ≤ 11)) ha.le))
    (by
      intro j hj
      rw [withoutWindowPair_coeff,if_neg (by omega),if_neg (by omega),sub_zero,sub_zero]
      exact (bounds.2 j hj).trans (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
          (window_linear_geometric (by omega : 0<j-(h+1)) (le_refl (6:ℝ))) ha.le))
  exact e.trans_lt (by linarith only [ha])

private theorem window_norm_of_quadratic_bounds (P : ℝ[X]) {h : ℕ} {L U a : ℝ} (ha : 0 < a)
    (bounds : windowTailBounds P h L U a 13 13 24 2) :
    frontCoefficientNorm (withoutWindowPair P h) h L U < (1/4)*a := by
  have hg {l : ℕ} (hl : 0 < l) : a*windowTail 13 24 2 l ≤ (a*(13/18))*(18/125)^l := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (window_quadratic_geometric hl) ha.le
  have e := front_norm_of_two_geometric_tails (withoutWindowPair P h) (h:=h) (L:=L) (U:=U)
    (C₀:=a*(13/18)) (C₁:=a*(13/18)) (ρ:=18/125) (by norm_num) (by norm_num)
    (by positivity) (by positivity) (by simp [withoutWindowPair_coeff]) (by simp [withoutWindowPair_coeff])
    (by
      intro j hj
      rw [withoutWindowPair_coeff,if_neg (by omega),if_neg (by omega),sub_zero,sub_zero]
      exact (bounds.1 j hj).trans (hg (by omega)))
    (by
      intro j hj
      rw [withoutWindowPair_coeff,if_neg (by omega),if_neg (by omega),sub_zero,sub_zero]
      exact (bounds.2 j hj).trans (hg (by omega)))
  exact e.trans_lt (by linarith only [ha])

theorem signed_root_from_low_aspect_tails_from_1000 (P Q : ℝ[X]) {h : ℕ} {a u : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hc : P.coeff h=a) (hb : u*P.coeff (h+1)=a)
    (ho : windowTailBounds P h (17/20*u) (23/20*u) a 11 6 6 1)
    (hs₀ : (Q-C (h:ℝ)*P).coeff h ≤ (59/100)*a)
    (hs₁ : (999/1000)*a ≤ u*(Q-C (h:ℝ)*P).coeff (h+1))
    (hs : windowTailBounds (Q-C (h:ℝ)*P) h (17/20*u) (23/20*u) a 13 13 24 2) :
    ∃ w ∈ Ioo (17/20*u) (23/20*u), P.eval (-w) = 0 ∧ 0 < (-1:ℝ)^(h+1)*Q.eval (-w) :=
  signed_root_in_window_of_margin P Q ha hu hc hb
    (window_norm_of_linear_bounds P ha ho) hs₀ hs₁ (window_norm_of_quadratic_bounds _ ha hs) (by norm_num)

theorem signed_root_from_low_aspect_tails (P Q : ℝ[X]) {h : ℕ} {a u : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hc : P.coeff h=a) (hb : u*P.coeff (h+1)=a)
    (ho : windowTailBounds P h (17/20*u) (23/20*u) a 11 6 6 1)
    (hs₀ : (Q-C (h:ℝ)*P).coeff h ≤ (57/100)*a)
    (hs₁ : (999/1000)*a ≤ u*(Q-C (h:ℝ)*P).coeff (h+1))
    (hs : windowTailBounds (Q-C (h:ℝ)*P) h (17/20*u) (23/20*u) a 13 13 24 2) :
    ∃ w ∈ Ioo (17/20*u) (23/20*u), P.eval (-w) = 0 ∧ 0 < (-1:ℝ)^(h+1)*Q.eval (-w) :=
  signed_root_from_low_aspect_tails_from_1000 P Q ha hu hc hb ho
    (hs₀.trans (mul_le_mul_of_nonneg_right (by norm_num) ha.le)) hs₁ hs

theorem signed_root_from_intermediate_tails (P Q : ℝ[X]) {h : ℕ} {a u : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hc : P.coeff h=a) (hb : u*P.coeff (h+1)=a)
    (ho : windowTailBounds P h (17/20*u) (23/20*u) a 11 6 6 1)
    (hs₀ : (Q-C (h:ℝ)*P).coeff h ≤ (46/100)*a)
    (hs₁ : (999/1000)*a ≤ u*(Q-C (h:ℝ)*P).coeff (h+1))
    (hs : windowTailBounds (Q-C (h:ℝ)*P) h (17/20*u) (23/20*u) a 13 13 24 2) :
    ∃ w ∈ Ioo (17/20*u) (23/20*u), P.eval (-w) = 0 ∧ 0 < (-1:ℝ)^(h+1)*Q.eval (-w) :=
  signed_root_in_window_of_margin P Q ha hu hc hb
    (window_norm_of_linear_bounds P ha ho) hs₀ hs₁ (window_norm_of_quadratic_bounds _ ha hs) (by norm_num)

#print axioms signed_root_from_low_aspect_tails
#print axioms signed_root_from_intermediate_tails
end OpenMathResearch.LongCycleExcedances
