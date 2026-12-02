import RepositoryColorCombinatorial

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Finset LongCycles Real OpenMathResearch.LongCycleExcedances

/-- For the rows above the finite prefix, rank `h+2` still belongs to the
near mesh even at the largest allowed central rank. -/
theorem small_row_exterior_near_neighbor {n h : ℕ} (hn : 251 ≤ n)
    (hH : h ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊) :
    h+2 ≤ ⌊sqrt (n:ℝ)/2⌋₊ := by
  have hr : (15:ℝ) ≤ sqrt (n:ℝ) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    norm_num
    exact_mod_cast (show 225 ≤ n by omega)
  have hhr : (h:ℝ) ≤ (7/20:ℝ)*sqrt (n:ℝ) :=
    (show (h:ℝ) ≤ ((⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊:ℕ):ℝ) by exact_mod_cast hH).trans
      (Nat.floor_le (by positivity))
  apply (Nat.le_floor_iff (by positivity)).mpr
  push_cast
  linarith only [hr,hhr]

private theorem small_row_far_geometry {n h j : ℕ} (hn : 251 ≤ n) (hN : n ≤ 999)
    (hH : h ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊) (hj : ⌊sqrt (n:ℝ)/2⌋₊ < j) :
    let p := h+1
    let l := j-p
    2 ≤ l ∧ p ≤ 12 ∧ p ≤ 3*(l+1) ∧ (j:ℝ)*p ≤ 11*(l:ℝ)*((l:ℝ)+1) := by
  let p := h+1
  let l := j-p
  change 2 ≤ l ∧ p ≤ 12 ∧ p ≤ 3*(l+1) ∧ (j:ℝ)*p ≤ 11*(l:ℝ)*((l:ℝ)+1)
  have hr : sqrt (n:ℝ) ≤ 32 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, by norm_num; exact_mod_cast (show n ≤ 1024 by omega)⟩
  have hhr : (h:ℝ) ≤ (7/20:ℝ)*sqrt (n:ℝ) :=
    (show (h:ℝ) ≤ ((⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊:ℕ):ℝ) by exact_mod_cast hH).trans
      (Nat.floor_le (by positivity))
  have h12 : p ≤ 12 := by
    by_contra! bad
    have hh : (12:ℝ) ≤ h := by exact_mod_cast (show 12 ≤ h by dsimp [p] at bad; omega)
    linarith only [hh,hhr,hr]
  have hlo := small_row_exterior_near_neighbor hn hH
  have hpj : p ≤ j := by dsimp [p]; omega
  have hsub : j = p+l := (Nat.add_sub_of_le hpj).symm
  have hl : 2 ≤ l := by dsimp [l,p]; omega
  have hjr := (Nat.floor_lt (by positivity : 0 ≤ sqrt (n:ℝ)/2)).mp hj
  have hjR : (j:ℝ) = (h:ℝ)+1+(l:ℝ) := by
    exact_mod_cast (show j = h+1+l from hsub)
  have hsep : 3*h < 7*(l+1) := by
    exact_mod_cast (show (3:ℝ)*h < 7*((l:ℝ)+1) by linarith only [hhr,hjr,hjR])
  refine ⟨hl,h12,by dsimp [p]; omega,?_⟩
  have hem : ∀ {P : ℕ}, p ≤ P → (j:ℝ)*p ≤ (P:ℝ)*((P:ℝ)+l) := by
    intro P hpP
    have hpP' : (p:ℝ) ≤ P := by exact_mod_cast hpP
    have hs : (j:ℝ) = (p:ℝ)+l := by exact_mod_cast hsub
    rw [hs]
    calc
      _ ≤ ((P:ℝ)+l)*P := mul_le_mul (by linarith only [hpP']) hpP'
        (Nat.cast_nonneg _) (by positivity)
      _ = _ := mul_comm _ _
  rcases eq_or_lt_of_le hl with h2|h3
  · have hb := hem (show p ≤ 7 by dsimp [p]; omega)
    have hlR : (l:ℝ) = 2 := by exact_mod_cast h2.symm
    rw [hlR] at hb ⊢
    exact hb.trans (by norm_num)
  rcases eq_or_lt_of_le (show 3 ≤ l by omega) with h3e|h4
  · have hb := hem (show p ≤ 10 by dsimp [p]; omega)
    have hlR : (l:ℝ) = 3 := by exact_mod_cast h3e.symm
    rw [hlR] at hb ⊢
    exact hb.trans (by norm_num)
  · have hb := hem h12
    have hlR : (4:ℝ) ≤ l := by exact_mod_cast (show 4 ≤ l by omega)
    have hpos := mul_nonneg (sub_nonneg.mpr hlR) (show 0 ≤ 11*(l:ℝ)+43 by positivity)
    exact hb.trans (by norm_num; nlinarith only [hpos])

private theorem real_count_single_cycle_lower {n p k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (p:ℝ)^(n-1) ≤ ColorAnchor.realCount n p k := by
  rw [ColorAnchor.realCount_recurrence n p k hk (by omega)]
  have term (m : ℕ) : 0 ≤ (((n-1).choose (m-1)):ℝ) *
      ∑ j ∈ range (p+1), (j:ℝ)^(m-1) * ColorAnchor.realCount (n-m) (p-j) k :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun j _ =>
      mul_nonneg (by positivity) (ColorAnchor.realCount_bounds _ _ _).1)
  have outer := single_le_sum (fun m _ => term m)
    (mem_Icc.mpr ⟨hkn,le_rfl⟩ : n ∈ Icc k n)
  have inner := single_le_sum (fun j _ => mul_nonneg
      (pow_nonneg (Nat.cast_nonneg j) (n-1))
      (ColorAnchor.realCount_bounds (n-n) (p-j) k).1)
    (mem_range.mpr (Nat.lt_succ_self p))
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self] at outer inner
  rw [ColorAnchor.realCount_zero 0 k (by omega),if_pos rfl,mul_one] at inner
  exact inner.trans outer

private theorem small_row_normalized_lower {n p k : ℕ} (hn : 251 ≤ n) (hN : n ≤ 999)
    (hp : 0 < p) (h12 : p ≤ 12) (hk : 2 ≤ k) (hkn : k ≤ n) :
    (9/10:ℝ)/(p:ℝ) ≤ (enumerator n k).coeff p/(p:ℝ)^n := by
  have hpR : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have hpOne : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hpTwelve : (p:ℝ) ≤ 12 := by exact_mod_cast h12
  have hpow : 0 < (p:ℝ)^n := pow_pos hpR _
  have hbase : 0 ≤ 1-1/(p:ℝ) := sub_nonneg.mpr ((div_le_one hpR).mpr hpOne)
  have hcap : 1-1/(p:ℝ) ≤ (11/12:ℝ) := by
    have hrec : (1/12:ℝ) ≤ 1/(p:ℝ) := one_div_le_one_div_of_le hpR hpTwelve
    linarith
  have hpowCap : (1-1/(p:ℝ))^n ≤ (11/12:ℝ)^251 :=
    (pow_le_pow_left₀ hbase hcap _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
  have hN' : (n:ℝ) ≤ 999 := by exact_mod_cast hN
  have herrorCap : 2*((n:ℝ)*(1-1/(p:ℝ))^n) ≤ (1/10:ℝ)/(p:ℝ) := by
    apply (le_div_iff₀ hpR).mpr
    have hProd : (n:ℝ)*(1-1/(p:ℝ))^n ≤ 999*(11/12:ℝ)^251 :=
      mul_le_mul hN' hpowCap (pow_nonneg hbase _) (by norm_num)
    calc
      _ ≤ (2*(999*(11/12:ℝ)^251))*12 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hProd (by norm_num)) hpTwelve hpR.le (by positivity)
      _ ≤ _ := by norm_num
  have low := real_count_single_cycle_lower (p:=p) hk hkn
  have hdensity : 1/(p:ℝ) ≤ ColorAnchor.realCount n p k/(p:ℝ)^n := by
    apply (le_div_iff₀ hpow).mpr
    have hex : n-1+1=n := by omega
    have heq : (p:ℝ)^n = (p:ℝ)^(n-1)*(p:ℝ) := by rw [← pow_succ,hex]
    calc
      _ = (p:ℝ)^(n-1) := by rw [heq]; field_simp
      _ ≤ _ := low
  have he := (original_color_acceptance_error (by omega : 0 < n) hp hk).2.trans herrorCap
  rw [sub_div] at he
  linarith only [he, hdensity, div_sub_div_same (1:ℝ) (1/10) (p:ℝ)]

/-- Uniform exterior tail bounds for the actual adjacent normalized rows
just above the checked finite prefix. -/
theorem original_small_row_far_color_ratios {n k h j : ℕ}
    (hn : 251 ≤ n) (hN : n ≤ 999) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hH : h ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊) (hj : ⌊sqrt (n:ℝ)/2⌋₊ < j) :
    let l := j-(h+1)
    let α (m p : ℕ) := (enumerator m k).coeff p/(p:ℝ)^m
    2 ≤ l ∧ 0 < α n (h+1) ∧
      1/α n (h+1) ≤ (10/3)*((l:ℝ)+1) ∧
      α n j/α n (h+1) ≤ (10/3)*((l:ℝ)+1) ∧
      |(j:ℝ)*(α (n+1) j-α n j)|/α n (h+1) ≤ 15*(l:ℝ)*((l:ℝ)+1) := by
  let p := h+1
  let l := j-p
  let α (m q : ℕ) := (enumerator m k).coeff q/(q:ℝ)^m
  change 2 ≤ l ∧ 0 < α n p ∧
    1/α n p ≤ (10/3)*((l:ℝ)+1) ∧
    α n j/α n p ≤ (10/3)*((l:ℝ)+1) ∧
    |(j:ℝ)*(α (n+1) j-α n j)|/α n p ≤ 15*(l:ℝ)*((l:ℝ)+1)
  obtain ⟨hl,h12,hp3,hjp⟩ := small_row_far_geometry hn hN hH hj
  change 2 ≤ l at hl
  change p ≤ 12 at h12
  change p ≤ 3*(l+1) at hp3
  change (j:ℝ)*p ≤ 11*(l:ℝ)*((l:ℝ)+1) at hjp
  have hp : 0 < p := by dsimp [p]; omega
  have hpR : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have hjp0 : 0 < j := by omega
  have low : (9/10:ℝ)/p ≤ α n p := small_row_normalized_lower hn hN hp h12 hk hkn
  have ha : 0 < α n p := (div_pos (by norm_num : (0:ℝ)<9/10) hpR).trans_le low
  have hrec : 1/α n p ≤ (10/9)*(p:ℝ) := by
    have hg := (div_le_iff₀ hpR).mp low
    apply (div_le_iff₀ ha).mpr
    nlinarith only [hg]
  have h3 : 1/α n p ≤ (10/3)*((l:ℝ)+1) := by
    have ht : (p:ℝ) ≤ 3*((l:ℝ)+1) := by exact_mod_cast hp3
    linarith only [hrec,ht]
  have env (m : ℕ) : 0 ≤ α m j ∧ α m j ≤ 1 := by
    obtain ⟨lo,hi⟩ := RunColors.original_coeff_envelope m k j hk
    have hpow : (0:ℝ) < (j:ℝ)^m := pow_pos (Nat.cast_pos.mpr hjp0) _
    exact ⟨div_nonneg lo hpow.le,(div_le_one hpow).mpr hi⟩
  have hdiff : |α (n+1) j-α n j| ≤ 1 := abs_le.mpr
    ⟨by linarith only [(env (n+1)).1,(env n).2],
      by linarith only [(env (n+1)).2,(env n).1]⟩
  refine ⟨hl,ha,h3,(div_le_div_of_nonneg_right (env n).2 ha.le).trans h3,?_⟩
  calc
    _ ≤ (j:ℝ)/α n p := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg j)]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (Nat.cast_nonneg j) hdiff) ha.le
    _ = (j:ℝ)*(1/α n p) := by ring
    _ ≤ (10/9)*((j:ℝ)*p) := by
      calc
        _ ≤ (j:ℝ)*((10/9)*(p:ℝ)) := mul_le_mul_of_nonneg_left hrec (Nat.cast_nonneg j)
        _ = _ := by ring
    _ ≤ _ := by
      nlinarith only [hjp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) l)
        (show (0:ℝ) ≤ (l:ℝ)+1 by positivity)]

#print axioms small_row_exterior_near_neighbor
#print axioms original_small_row_far_color_ratios
end RepositoryQuotientAudit
