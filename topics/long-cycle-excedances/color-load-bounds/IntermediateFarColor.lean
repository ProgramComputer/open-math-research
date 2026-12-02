import IntermediateColorLower

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles Real OpenMathResearch.LongCycleExcedances

private theorem intermediate_far_geometry {n h j : ℕ} (hn : 1000 ≤ n)
    (hH : h ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊) (hj : ⌊sqrt (n:ℝ)/2⌋₊ < j) :
    4 ≤ j-(h+1) ∧ h+1 ≤ 4*(j-(h+1)) := by
  let r := sqrt (n:ℝ)
  have hr : (30:ℝ) ≤ r := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    norm_num
    exact_mod_cast (show 900 ≤ n by omega)
  have hhr : (h:ℝ) ≤ (7/20:ℝ)*r :=
    (show (h:ℝ) ≤ ((⌊(7/20:ℝ)*r⌋₊:ℕ):ℝ) by exact_mod_cast hH).trans
      (Nat.floor_le (by positivity))
  have hjr : r/2 < (j:ℝ) := (Nat.floor_lt (by positivity)).mp hj
  have hle : h+1 ≤ j := by
    exact_mod_cast (show (h:ℝ)+1 ≤ j by linarith only [hr,hhr,hjr])
  have hsub : ((j-(h+1):ℕ):ℝ) = (j:ℝ)-((h:ℝ)+1) := by
    rw [Nat.cast_sub hle,Nat.cast_add,Nat.cast_one]
  have hgap : (7/2:ℝ) < ((j-(h+1):ℕ):ℝ) := by
    rw [hsub]
    linarith only [hr,hhr,hjr]
  have hfour : 4 ≤ j-(h+1) := by
    by_contra! hbad
    have hbad' : ((j-(h+1):ℕ):ℝ) ≤ 3 := by
      exact_mod_cast (show j-(h+1) ≤ 3 by omega)
    linarith only [hgap,hbad']
  refine ⟨hfour,?_⟩
  exact_mod_cast (show (h:ℝ)+1 ≤ 4*((j-(h+1):ℕ):ℝ) by
    rw [hsub]
    linarith only [hr,hhr,hjr])

private theorem intermediate_far_normalized_envelope {n k p : ℕ} (hk : 2 ≤ k)
    (hp : 0 < p) :
    0 ≤ (enumerator n k).coeff p/(p:ℝ)^n ∧
      (enumerator n k).coeff p/(p:ℝ)^n ≤ 1 := by
  have he : 0 ≤ (enumerator n k).coeff p ∧
      (enumerator n k).coeff p ≤ (p:ℝ)^n := RunColors.original_coeff_envelope n k p hk
  have hpow : (0:ℝ) < (p:ℝ)^n := pow_pos (Nat.cast_pos.mpr hp) _
  exact ⟨div_nonneg he.1 hpow.le,(div_le_one hpow).2 he.2⟩

/-- At far ranks the original coefficient envelope controls the normalized
old coefficient and adjacent increment relative to the old central rank. -/
theorem original_intermediate_far_color_ratios {n k h j : ℕ}
    (hn : 1000 ≤ n) (hN : n ≤ 10000) (hlo : 4*k ≤ n) (hhi : n ≤ 21*k)
    (hH : h ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊) (hj : ⌊sqrt (n:ℝ)/2⌋₊ < j) :
    let l := j-(h+1)
    let α (m p : ℕ) := (enumerator m k).coeff p/(p:ℝ)^m
    4 ≤ l ∧ j ≤ 5*l ∧ 0 < α n (h+1) ∧
      1/α n (h+1) ≤ 3*((l:ℝ)+1) ∧
      α n j/α n (h+1) ≤ 3*((l:ℝ)+1) ∧
      |(j:ℝ)*(α (n+1) j-α n j)|/α n (h+1) ≤ 15*(l:ℝ)*((l:ℝ)+1) := by
  let p := h+1
  let l := j-p
  let α (m q : ℕ) := (enumerator m k).coeff q/(q:ℝ)^m
  change 4 ≤ l ∧ j ≤ 5*l ∧ 0 < α n p ∧
    1/α n p ≤ 3*((l:ℝ)+1) ∧ α n j/α n p ≤ 3*((l:ℝ)+1) ∧
    |(j:ℝ)*(α (n+1) j-α n j)|/α n p ≤ 15*(l:ℝ)*((l:ℝ)+1)
  obtain ⟨hl,hp4⟩ := intermediate_far_geometry hn hH hj
  change 4 ≤ l at hl
  change p ≤ 4*l at hp4
  have hj5 : j ≤ 5*l := by dsimp only [l] at hl hp4 ⊢; omega
  have hp : 0 < p := by dsimp [p]; omega
  have hpr : p ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊+1 := Nat.add_le_add_right hH 1
  have hlow := original_intermediate_front_alpha_lower_at_rank hn hN hp hlo hhi hpr
  let a : ℝ := (k:ℝ)*p/n
  let D : ℝ := 100*(1+(8/3:ℝ)*a)
  change 99/D ≤ α n p at hlow
  have hD : 0 < D := by dsimp [D,a]; positivity
  have hα := (div_pos (by norm_num : (0:ℝ)<99) hD).trans_le hlow
  have hk : 2 ≤ k := by omega
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hkq : (k:ℝ)/n ≤ 1/4 := (div_le_iff₀ hn0).2 (by
    have hlo' : 4*(k:ℝ) ≤ n := by exact_mod_cast hlo
    linarith only [hlo'])
  have hal : a ≤ (l:ℝ) := by
    have hp4' : (p:ℝ) ≤ 4*(l:ℝ) := by exact_mod_cast hp4
    calc
      _ = ((k:ℝ)/n)*p := by dsimp [a]; ring
      _ ≤ (1/4:ℝ)*p := mul_le_mul_of_nonneg_right hkq (Nat.cast_nonneg p)
      _ ≤ _ := by linarith only [hp4']
  have hDc : D ≤ 99*(3*((l:ℝ)+1)) := by
    dsimp only [D]
    linarith only [hal, Nat.cast_nonneg (α:=ℝ) l]
  have hinv : 1/α n p ≤ 3*((l:ℝ)+1) := by
    have hscaled := (div_le_iff₀ hD).mp hlow
    have hprod := mul_le_mul_of_nonneg_left hDc hα.le
    apply (div_le_iff₀ hα).2
    nlinarith only [hscaled,hprod]
  have hj0 : 0 < j := by omega
  have hj5' : (j:ℝ) ≤ 5*(l:ℝ) := by exact_mod_cast hj5
  have ha : 0 ≤ α n j ∧ α n j ≤ 1 := intermediate_far_normalized_envelope hk hj0
  have hb : 0 ≤ α (n+1) j ∧ α (n+1) j ≤ 1 := intermediate_far_normalized_envelope hk hj0
  have hdiff : |α (n+1) j-α n j| ≤ 1 := abs_le.mpr
    ⟨by linarith only [ha.2,hb.1],by linarith only [ha.1,hb.2]⟩
  refine ⟨hl,hj5,hα,hinv,(div_le_div_of_nonneg_right ha.2 hα.le).trans hinv,?_⟩
  calc
    _ ≤ (j:ℝ)/α n p := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg j)]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (Nat.cast_nonneg j) hdiff) hα.le
    _ = (j:ℝ)*(1/α n p) := by ring
    _ ≤ (5*(l:ℝ))*(3*((l:ℝ)+1)) :=
      mul_le_mul hj5' hinv (by positivity) (by positivity)
    _ = _ := by ring

private theorem low_aspect_far_geometry {n h j : ℕ} (hn : 1000 ≤ n)
    (hH : h ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊) (hj : ⌊sqrt (n:ℝ)/2⌋₊ < j) :
    let l := j-(h+1)
    4 ≤ l ∧ 3*h < 7*(l+1) ∧ (3300 ≤ n → 8 ≤ l) := by
  let r := sqrt (n:ℝ)
  let l := j-(h+1)
  have hr : (31:ℝ) ≤ r := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    norm_num
    exact_mod_cast (show 961 ≤ n by omega)
  have hhr : (h:ℝ) ≤ (7/20:ℝ)*r :=
    (show (h:ℝ) ≤ ((⌊(7/20:ℝ)*r⌋₊:ℕ):ℝ) by exact_mod_cast hH).trans
      (Nat.floor_le (by positivity))
  have hjr : r/2 < (j:ℝ) := (Nat.floor_lt (by positivity)).mp hj
  have hle : h+1 ≤ j := by
    exact_mod_cast (show (h:ℝ)+1 ≤ j by linarith only [hr,hhr,hjr])
  have hsub : (l:ℝ) = (j:ℝ)-((h:ℝ)+1) := by
    dsimp only [l]
    rw [Nat.cast_sub hle,Nat.cast_add,Nat.cast_one]
  have hgap : (3:ℝ) < (l:ℝ) := by
    rw [hsub]
    linarith only [hr,hhr,hjr]
  have height : 4 ≤ l := by
    by_contra! hbad
    have hbad' : (l:ℝ) ≤ 3 := by exact_mod_cast (show l ≤ 3 by omega)
    linarith only [hgap,hbad']
  have hrel : (3:ℝ)*(h:ℝ) < 7*((l:ℝ)+1) := by
    rw [hsub]
    linarith only [hhr,hjr]
  refine ⟨height,by exact_mod_cast hrel,?_⟩
  intro hlarge
  have hr' : (57:ℝ) ≤ r := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    norm_num
    exact_mod_cast (show 3249 ≤ n by omega)
  by_contra! hbad
  have hbad' : (l:ℝ) ≤ 7 := by exact_mod_cast (show l ≤ 7 by omega)
  rw [hsub] at hbad'
  linarith only [hr',hhr,hjr,hbad']

private theorem low_aspect_far_rank_budget {h l : ℕ} (hl : 4 ≤ l) (hsep : 3*h < 7*(l+1)) :
    h+1+l ≤ 4*l ∧
      100*(1+(4/3:ℝ)*((h:ℝ)+1)) ≤ 99*((7/2:ℝ)*((l:ℝ)+1)) := by
  have hi : 1400+800*h ≤ 2079*(l+1) := by
    by_cases four : l=4 <;> omega
  constructor
  · omega
  · have realbound : (1400:ℝ)+800*h ≤ 2079*((l:ℝ)+1) := by exact_mod_cast hi
    linarith only [realbound]

/-- Far-rank ratio bounds for the original rows between aspects two and four. -/
theorem original_low_aspect_intermediate_far_ratios_from_1000 {n k h j : ℕ}
    (hn : 1000 ≤ n) (hN : n ≤ 10000) (hlo : 2*k ≤ n) (hhi : n ≤ 4*k)
    (hH : h ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊) (hj : ⌊sqrt (n:ℝ)/2⌋₊ < j) :
    let l := j-(h+1)
    let α (m p : ℕ) := (enumerator m k).coeff p/(p:ℝ)^m
    4 ≤ l ∧ j ≤ 4*l ∧ 0 < α n (h+1) ∧
      1/α n (h+1) ≤ (7/2)*((l:ℝ)+1) ∧
      α n j/α n (h+1) ≤ (128/25)*((l:ℝ)+1) ∧
      |(j:ℝ)*(α (n+1) j-α n j)|/α n (h+1) ≤ 15*(l:ℝ)*((l:ℝ)+1) := by
  let p := h+1
  let l := j-p
  let α (m q : ℕ) := (enumerator m k).coeff q/(q:ℝ)^m
  change 4 ≤ l ∧ j ≤ 4*l ∧ 0 < α n p ∧
    1/α n p ≤ (7/2)*((l:ℝ)+1) ∧ α n j/α n p ≤ (128/25)*((l:ℝ)+1) ∧
    |(j:ℝ)*(α (n+1) j-α n j)|/α n p ≤ 15*(l:ℝ)*((l:ℝ)+1)
  obtain ⟨hl,hsep,_⟩ := low_aspect_far_geometry hn hH hj
  change 4 ≤ l at hl
  change 3*h < 7*(l+1) at hsep
  obtain ⟨hj4,hrank⟩ := low_aspect_far_rank_budget hl hsep
  have hj4 : j ≤ 4*l := by dsimp [l,p] at hj4 ⊢; omega
  have hp : 0 < p := by dsimp [p]; omega
  have hpr : p ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊+1 := Nat.add_le_add_right hH 1
  have hlow := original_intermediate_front_alpha_lower_at_rank_from_two
    (by omega) hN hp hlo (by omega : n ≤ 21*k) hpr
  let a : ℝ := (k:ℝ)*p/n
  let D : ℝ := 100*(1+(8/3:ℝ)*a)
  change 99/D ≤ α n p at hlow
  have hD : 0 < D := by dsimp [D,a]; positivity
  have hα := (div_pos (by norm_num : (0:ℝ)<99) hD).trans_le hlow
  have hk : 2 ≤ k := by omega
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hkq : (k:ℝ)/n ≤ 1/2 := (div_le_iff₀ hn0).2 (by
    have hlo' : 2*(k:ℝ) ≤ n := by exact_mod_cast hlo
    linarith only [hlo'])
  have hal : a ≤ ((h:ℝ)+1)/2 := by
    calc
      _ = ((k:ℝ)/n)*p := by dsimp [a]; ring
      _ ≤ (1/2:ℝ)*p := mul_le_mul_of_nonneg_right hkq (Nat.cast_nonneg p)
      _ = _ := by dsimp only [p]; push_cast; ring
  have hDc : D ≤ 99*((7/2:ℝ)*((l:ℝ)+1)) := by
    dsimp only [D]
    linarith only [hal,hrank]
  have hinv : 1/α n p ≤ (7/2)*((l:ℝ)+1) := by
    have hscaled := (div_le_iff₀ hD).mp hlow
    have hprod := mul_le_mul_of_nonneg_left hDc hα.le
    apply (div_le_iff₀ hα).2
    nlinarith only [hscaled,hprod]
  have hj0 : 0 < j := by omega
  have hj4' : (j:ℝ) ≤ 4*(l:ℝ) := by exact_mod_cast hj4
  have ha : 0 ≤ α n j ∧ α n j ≤ 1 := intermediate_far_normalized_envelope hk hj0
  have hb : 0 ≤ α (n+1) j ∧ α (n+1) j ≤ 1 := intermediate_far_normalized_envelope hk hj0
  have hdiff : |α (n+1) j-α n j| ≤ 1 := abs_le.mpr
    ⟨by linarith only [ha.2,hb.1],by linarith only [ha.1,hb.2]⟩
  refine ⟨hl,hj4,hα,hinv,?_,?_⟩
  · exact ((div_le_div_of_nonneg_right ha.2 hα.le).trans hinv).trans (by
      linarith only [Nat.cast_nonneg (α:=ℝ) l])
  · calc
      _ ≤ (j:ℝ)/α n p := by
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg j)]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (Nat.cast_nonneg j) hdiff) hα.le
      _ = (j:ℝ)*(1/α n p) := by ring
      _ ≤ (4*(l:ℝ))*((7/2:ℝ)*((l:ℝ)+1)) :=
        mul_le_mul hj4' hinv (by positivity) (by positivity)
      _ ≤ _ := by
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) (show (0:ℝ) ≤ (l:ℝ)+1 by positivity)]

theorem original_low_aspect_intermediate_far_ratios {n k h j : ℕ}
    (hn : 3300 ≤ n) (hN : n ≤ 10000) (hlo : 2*k ≤ n) (hhi : n ≤ 4*k)
    (hH : h ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊) (hj : ⌊sqrt (n:ℝ)/2⌋₊ < j) :
    let l := j-(h+1)
    let α (m p : ℕ) := (enumerator m k).coeff p/(p:ℝ)^m
    8 ≤ l ∧ j ≤ 4*l ∧ 0 < α n (h+1) ∧
      1/α n (h+1) ≤ (7/2)*((l:ℝ)+1) ∧
      α n j/α n (h+1) ≤ (128/25)*((l:ℝ)+1) ∧
      |(j:ℝ)*(α (n+1) j-α n j)|/α n (h+1) ≤ 15*(l:ℝ)*((l:ℝ)+1) := by
  have e := original_low_aspect_intermediate_far_ratios_from_1000 (by omega) hN hlo hhi hH hj
  exact ⟨(low_aspect_far_geometry (by omega) hH hj).2.2 hn,e.2⟩

#print axioms original_low_aspect_intermediate_far_ratios_from_1000
#print axioms original_low_aspect_intermediate_far_ratios
#print axioms original_intermediate_far_color_ratios
end RepositoryQuotientAudit
