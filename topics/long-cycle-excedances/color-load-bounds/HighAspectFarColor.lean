import FactorFiveSuppression

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles Real Finset OpenMathResearch.LongCycleExcedances

/-- Uniform adjacent-rank suppression from the weighted original coefficient
bound for rows at least one thousand. -/
theorem original_large_row_factor_five_suppression {n k h : ℕ} (hn : 1000 ≤ n)
    (hk : 2 ≤ k) (hkn : k ≤ n) (hh : 0 < h)
    (hH : h ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊) :
    let α (p : ℕ) := (enumerator n k).coeff p/(p:ℝ)^n
    max (α h/α (h+1)) (α (h+1)/α h)*exp (-((n:ℝ)/((h:ℝ)+1)^2)) < 1/150 := by
  apply small_row_suppression_of_exp (by omega) hk hkn hh hH
  have hp : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have hnr : (1000:ℝ) ≤ n := by exact_mod_cast hn
  by_cases h10 : h ≤ 10
  · have hr : (1:ℝ) ≤ h := by exact_mod_cast hh
    have hc : (h:ℝ) ≤ 10 := by exact_mod_cast h10
    have hratio : ((h:ℝ)+1)/h ≤ 2 := (div_le_iff₀ hp).mpr (by linarith only [hr])
    have hs : (8:ℝ) ≤ (n:ℝ)/((h:ℝ)+1)^2 := by
      have sq := pow_le_pow_left₀ (by positivity : 0 ≤ (h:ℝ)+1)
        (show (h:ℝ)+1 ≤ 11 by linarith only [hc]) 2
      exact (le_div_iff₀ (by positivity)).mpr (by linarith only [sq,hnr])
    have ht := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 8) 9
    norm_num [sum_range_succ,Nat.factorial] at ht
    calc
      _ = 750*(((h:ℝ)+1)/h) := by ring
      _ ≤ 1500 := by linarith only [hratio]
      _ < exp 8 := by linarith only [ht]
      _ ≤ _ := exp_le_exp.mpr hs
  · have hr : (11:ℝ) ≤ h := by exact_mod_cast (show 11 ≤ h by omega)
    have hratio : ((h:ℝ)+1)/h ≤ 12/11 := (div_le_iff₀ hp).mpr (by linarith only [hr])
    have root : (31:ℝ) ≤ sqrt (n:ℝ) :=
      (le_sqrt (by norm_num) (by positivity)).mpr (by
        norm_num
        exact_mod_cast (show 961 ≤ n by omega))
    have hc := (Nat.cast_le.mpr hH).trans (Nat.floor_le (by positivity))
    have ha : (h:ℝ)+1 ≤ (7/20+1/31)*sqrt (n:ℝ) := by linarith only [hc,root]
    have sq := pow_le_pow_left₀ (by positivity : 0 ≤ (h:ℝ)+1) ha 2
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg n)] at sq
    have hs : (34/5:ℝ) ≤ (n:ℝ)/((h:ℝ)+1)^2 := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [sq,hnr]
    have ht := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 34/5) 11
    norm_num [sum_range_succ,Nat.factorial] at ht
    calc
      _ = 750*(((h:ℝ)+1)/h) := by ring
      _ ≤ 9000/11 := by linarith only [hratio]
      _ < exp (34/5) := by linarith only [ht]
      _ ≤ _ := exp_le_exp.mpr hs

private theorem high_aspect_far_geometry {n h j : ℕ} (hn : 1000 ≤ n)
    (hH : h ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊) (hj : ⌊sqrt (n:ℝ)/2⌋₊ < j) :
    let l := j-(h+1)
    4 ≤ l ∧ j ≤ 5*l ∧ 4*(h+1)^2 ≤ n := by
  let r := sqrt (n:ℝ)
  have root : (30:ℝ) ≤ r := (le_sqrt (by norm_num) (by positivity)).mpr (by
    norm_num
    exact_mod_cast (show 900 ≤ n by omega))
  have hcenter : (h:ℝ) ≤ 7/20*r := (Nat.cast_le.mpr hH).trans (Nat.floor_le (by positivity))
  have jr : r/2 < (j:ℝ) := (Nat.floor_lt (by positivity)).mp hj
  have hrank : (h:ℝ)+1 ≤ r/2 := by linarith only [root,hcenter]
  have hle : h+1 ≤ j := by exact_mod_cast hrank.trans (le_of_lt jr)
  have shift : ((j-(h+1):ℕ):ℝ) = (j:ℝ)-((h:ℝ)+1) := by
    rw [Nat.cast_sub hle,Nat.cast_add,Nat.cast_one]
  have h4 : 4 ≤ j-(h+1) := by
    by_contra! bad
    have hbad : ((j-(h+1):ℕ):ℝ) ≤ 3 := by exact_mod_cast (show j-(h+1) ≤ 3 by omega)
    rw [shift] at hbad
    linarith only [root,hcenter,jr,hbad]
  have h5 : j ≤ 5*(j-(h+1)) := by
    exact_mod_cast (show (j:ℝ) ≤ 5*((j-(h+1):ℕ):ℝ) by rw [shift]; linarith only [root,hcenter,jr])
  have sq := pow_le_pow_left₀ (by positivity : 0 ≤ (h:ℝ)+1) hrank 2
  have nSq : r^2 = (n:ℝ) := sq_sqrt (Nat.cast_nonneg n)
  have hmesh : (4:ℝ)*((h:ℝ)+1)^2 ≤ n := by nlinarith only [sq,nSq]
  exact ⟨h4,h5,by exact_mod_cast hmesh⟩

/-- Far signed tail for the literal normalized adjacent exterior coefficients
through size 9999 and from aspect twenty. -/
theorem original_high_aspect_far_color_ratios {n k h j : ℕ}
    (hn : 1000 ≤ n) (hN : n ≤ 9999) (hk : 2 ≤ k) (ha : 20*k ≤ n)
    (hH : h ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊) (hj : ⌊sqrt (n:ℝ)/2⌋₊ < j) :
    let l := j-(h+1)
    let α (m p : ℕ) := (enumerator m k).coeff p/(p:ℝ)^m
    4 ≤ l ∧ 0 < α n (h+1) ∧
      1/α n (h+1) ≤ 3*((l:ℝ)+1) ∧
      α n j/α n (h+1) ≤ 3*((l:ℝ)+1) ∧
      |(j:ℝ)*(α (n+1) j-α n j)|/α n (h+1) ≤ 15*(l:ℝ)*((l:ℝ)+1) := by
  let p := h+1
  let l := j-p
  let α (m q : ℕ) := (enumerator m k).coeff q/(q:ℝ)^m
  change 4 ≤ l ∧ 0 < α n p ∧ 1/α n p ≤ 3*((l:ℝ)+1) ∧
    α n j/α n p ≤ 3*((l:ℝ)+1) ∧
    |(j:ℝ)*(α (n+1) j-α n j)|/α n p ≤ 15*(l:ℝ)*((l:ℝ)+1)
  obtain ⟨hl,hj5,hmesh⟩ := high_aspect_far_geometry hn hH hj
  change 4 ≤ l at hl
  change j ≤ 5*l at hj5
  have hp : 0 < p := Nat.succ_pos h
  have hpR : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have hkR : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hroot : sqrt (n:ℝ) ≤ 100 :=
    sqrt_le_iff.mpr ⟨by norm_num, by norm_num; exact_mod_cast (show n ≤ 10000 by omega)⟩
  have h35 : (h:ℝ) ≤ 7/20*sqrt (n:ℝ) := (Nat.cast_le.mpr hH).trans (Nat.floor_le (by positivity))
  have hp36 : (p:ℝ) ≤ 36 := by dsimp only [p]; push_cast; linarith only [hroot,h35]
  have hna : 20*(k:ℝ) ≤ n := by exact_mod_cast ha
  have half : (1/2:ℝ) ≤ (n:ℝ)/((k:ℝ)*p) := by
    apply (le_div_iff₀ (mul_pos hkR hpR)).mpr
    have hh := mul_le_mul_of_nonneg_left hp36 hkR.le
    nlinarith only [hh,hna,hkR]
  have alower : (1/10:ℝ) ≤ α n p := by
    have bound := original_weighted_lower_envelope (q:=p) (by omega : 64 ≤ n) hk (by omega) hp hmesh
    have hmin := le_min (by norm_num : (1/2:ℝ) ≤ 1) half
    exact (by linarith only [hmin] : (1/10:ℝ) ≤ min 1 ((n:ℝ)/(k*p))/5).trans bound
  have apos : 0 < α n p := (by norm_num : (0:ℝ) < 1/10).trans_le alower
  have hrec : 1/α n p ≤ 10 := (div_le_iff₀ apos).mpr (by linarith only [alower])
  have hlR : (4:ℝ) ≤ l := by exact_mod_cast hl
  have hrecCap : 1/α n p ≤ 3*((l:ℝ)+1) := by linarith only [hrec,hlR]
  have jpos : 0 < j := by omega
  have env (m : ℕ) : 0 ≤ α m j ∧ α m j ≤ 1 := by
    obtain ⟨lo,hi⟩ := RunColors.original_coeff_envelope m k j hk
    have hpow : (0:ℝ) < (j:ℝ)^m := pow_pos (Nat.cast_pos.mpr jpos) _
    exact ⟨div_nonneg lo hpow.le,(div_le_one hpow).mpr hi⟩
  have hdiff : |α (n+1) j-α n j| ≤ 1 := abs_le.mpr
    ⟨by linarith only [(env (n+1)).1,(env n).2],
      by linarith only [(env (n+1)).2,(env n).1]⟩
  refine ⟨hl,apos,hrecCap,(div_le_div_of_nonneg_right (env n).2 apos.le).trans hrecCap,?_⟩
  calc
    _ ≤ (j:ℝ)/α n p := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg j)]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg j) hdiff) apos.le
    _ = (j:ℝ)*(1/α n p) := by ring
    _ ≤ (5*(l:ℝ))*(3*((l:ℝ)+1)) :=
      mul_le_mul (by exact_mod_cast hj5) hrecCap (by positivity) (by positivity)
    _ = _ := by ring

#print axioms original_large_row_factor_five_suppression
#print axioms original_high_aspect_far_color_ratios
end RepositoryQuotientAudit
