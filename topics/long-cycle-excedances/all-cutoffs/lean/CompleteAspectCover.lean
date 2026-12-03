import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
namespace RepositoryQuotientAudit

/-- Lower cutoff for each closed aspect interval in the all-angle cover.
The original-root assembly checks agreement with the generated certificate table. -/
def adaptiveThresholds : List (ℕ × ℕ) :=
  [(4,72),(5,72),(6,74),(7,79),(8,87),(9,98),(10,105),(11,119),
   (12,134),(13,149),(14,166),(15,184),(16,203),(17,223)]

def coveredByAdaptive (n k : ℕ) : Bool := adaptiveThresholds.any fun b =>
  decide (b.2 ≤ k ∧ b.1*k ≤ n ∧ n ≤ (b.1+1)*k)

private theorem below_band {a threshold n k : ℕ}
    (outside : coveredByAdaptive n k ≠ true) (band : (a,threshold) ∈ adaptiveThresholds)
    (left : a*k ≤ n) (right : n < (a+1)*k) : k < threshold := by
  by_contra! h
  apply outside
  exact List.any_eq_true.mpr ⟨(a,threshold),band,decide_eq_true ⟨h,left,right.le⟩⟩

/-- The physical sign ledger needs exactly the lower sizes and cutoffs
left by the closed adaptive bands in the strip of aspects four to thirteen. -/
def PhysicalResidual (n k : ℕ) : Prop :=
  251 ≤ n ∧ n < 1000 ∧ 4*k < n ∧ n < 13*k ∧ coveredByAdaptive n k ≠ true

theorem physical_cutoff_bounds {n k : ℕ} (h : PhysicalResidual n k) : 20 ≤ k ∧ k ≤ 99 := by
  obtain ⟨hn,hN,hlo,hhi,hout⟩ := h
  refine ⟨by omega,?_⟩
  by_contra! hbig
  have hh : n < 10*k := by omega
  have lower : 4*k ≤ n := by omega
  have aux : ∀ {a : ℕ}, 4 ≤ a → a ≤ 9 → a*k ≤ n → n < (a+1)*k → False := by
    intro a ha hA l u
    have exists_threshold : ∃ t : ℕ, (a,t) ∈ adaptiveThresholds ∧ t ≤ 98 := by
      interval_cases a
      · exact ⟨72,by decide,by decide⟩
      · exact ⟨72,by decide,by decide⟩
      · exact ⟨74,by decide,by decide⟩
      · exact ⟨79,by decide,by decide⟩
      · exact ⟨87,by decide,by decide⟩
      · exact ⟨98,by decide,by decide⟩
    obtain ⟨t,ht,hlim⟩ := exists_threshold
    have := below_band hout ht l u
    omega
  have hk : 0 < k := by omega
  exact aux (a:=n/k) ((Nat.le_div_iff_mul_le hk).mpr lower)
    (by have := (Nat.div_lt_iff_lt_mul hk).mpr hh; omega)
    (Nat.div_mul_le_self n k) ((Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _))

/-- Independent of the representation of the root lists. The two finite
families are the small rows and the exact physical sign ledger. -/
theorem complete_aspect_cover {P : ℕ → ℕ → Prop}
    (first : ∀ {n k}, 8 ≤ k → k ≤ n → n < 2*k → P n k)
    (outer : ∀ {n k}, 8 ≤ k → k ≤ n → (223 ≤ k ∨ 3996 ≤ n) → P n k)
    (short : ∀ {n k}, 8 ≤ k → 2*k ≤ n → n ≤ 250 → P n k)
    (physical : ∀ {n k}, PhysicalResidual n k → P n k)
    (wideLo : ∀ {n k}, 251 ≤ n → n < 1000 → 8 ≤ k → 20*k ≤ n → P n k)
    (wideHi : ∀ {n k}, 1000 ≤ n → n < 10000 → 8 ≤ k → 20*k ≤ n → P n k)
    (lower : ∀ {n k}, 251 ≤ n → n < 1000 → 13*k ≤ n → n < 20*k → P n k)
    (two : ∀ {n k}, 251 ≤ n → n < 10000 → 8 ≤ k → 2*k ≤ n → n+1 < 3*k → P n k)
    (early : ∀ {n k}, 251 ≤ n → n < 10000 → (n+1=3*k ∨ (3*k ≤ n ∧ n ≤ 4*k)) → P n k)
    (adaptive : ∀ {n k}, 251 ≤ n → n < 10000 → 8 ≤ k → 2*k ≤ n → n ≤ 20*k →
      coveredByAdaptive n k = true → P n k)
    (ten : ∀ {n k}, 1000 ≤ n → n ≤ 1143 → 91 ≤ k → k ≤ 104 → 10*k ≤ n → n < 11*k → P n k)
    (eleven : ∀ {n k}, 1000 ≤ n → n ≤ 1415 → 84 ≤ k → k ≤ 118 → 11*k ≤ n → n < 12*k → P n k)
    (twelve : ∀ {n k}, 1000 ≤ n → n ≤ 1728 → 77 ≤ k → k ≤ 133 → 12*k ≤ n → n < 13*k → P n k)
    (thirteen : ∀ {n k}, 1000 ≤ n → n ≤ 2071 → k ≤ 148 → 13*k ≤ n → n < 14*k → P n k)
    (fourteen : ∀ {n k}, 1000 ≤ n → n ≤ 2474 → k ≤ 165 → 14*k ≤ n → n < 15*k → P n k)
    (fifteen : ∀ {n k}, 1000 ≤ n → n ≤ 3000 → 15*k ≤ n → n < 18*k → P n k)
    (sixteen : ∀ {n k}, 3001 ≤ n → n ≤ 3995 → 16*k ≤ n → n < 18*k → P n k)
    (eighteen : ∀ {n k}, 1000 ≤ n → n < 10000 → 50 ≤ k → k ≤ 454 → 18*k ≤ n → n ≤ 20*k → P n k)
    {n k : ℕ} (hk : 8 ≤ k) (hkn : k ≤ n) : P n k := by
  by_cases hi : 223 ≤ k ∨ 3996 ≤ n
  · exact outer hk hkn hi
  by_cases single : n < 2*k
  · exact first hk hkn single
  by_cases low : n ≤ 250
  · exact short hk (by omega) low
  by_cases wide : 20*k ≤ n
  · by_cases small : n < 1000
    · exact wideLo (by omega) small hk wide
    · exact wideHi (by omega) (by omega) hk wide
  by_cases earlyTwo : n+1 < 3*k
  · exact two (by omega) (by omega) hk (by omega) earlyTwo
  by_cases earlyFour : n ≤ 4*k
  · exact early (by omega) (by omega) (by omega)
  by_cases h : coveredByAdaptive n k = true
  · exact adaptive (by omega) (by omega) hk (by omega) (by omega) h
  by_cases small : n < 1000
  · by_cases lowAspect : n < 13*k
    · exact physical ⟨by omega,small,by omega,lowAspect,h⟩
    · exact lower (by omega) small (by omega) (by omega)
  by_cases above : 18*k ≤ n
  · exact eighteen (by omega) (by omega) (by omega) (by omega) above (by omega)
  by_cases last : 16*k ≤ n
  · by_cases middle : n ≤ 3000
    · exact fifteen (by omega) middle (by omega) (by omega)
    · exact sixteen (by omega) (by omega) last (by omega)
  by_cases h15 : 15*k ≤ n
  · have := below_band (a:=15) (threshold:=184) h (by decide) h15 (by omega)
    exact fifteen (by omega) (by omega) (by omega) (by omega)
  by_cases h14 : 14*k ≤ n
  · have := below_band (a:=14) (threshold:=166) h (by decide) h14 (by omega)
    exact fourteen (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h13 : 13*k ≤ n
  · have := below_band (a:=13) (threshold:=149) h (by decide) h13 (by omega)
    exact thirteen (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h12 : 12*k ≤ n
  · have := below_band (a:=12) (threshold:=134) h (by decide) h12 (by omega)
    exact twelve (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h11 : 11*k ≤ n
  · have := below_band (a:=11) (threshold:=119) h (by decide) h11 (by omega)
    exact eleven (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h10 : 10*k ≤ n
  · have := below_band (a:=10) (threshold:=105) h (by decide) h10 (by omega)
    exact ten (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h9 : 9*k ≤ n
  · have := below_band (a:=9) (threshold:=98) h (by decide) h9 (by omega)
    omega
  by_cases h8 : 8*k ≤ n
  · have := below_band (a:=8) (threshold:=87) h (by decide) h8 (by omega)
    omega
  by_cases h7 : 7*k ≤ n
  · have := below_band (a:=7) (threshold:=79) h (by decide) h7 (by omega)
    omega
  by_cases h6 : 6*k ≤ n
  · have := below_band (a:=6) (threshold:=74) h (by decide) h6 (by omega)
    omega
  by_cases h5 : 5*k ≤ n
  · have := below_band (a:=5) (threshold:=72) h (by decide) h5 (by omega)
    omega
  by_cases h4 : 4*k ≤ n
  · have := below_band (a:=4) (threshold:=72) h (by decide) h4 (by omega)
    omega
  omega

#print axioms physical_cutoff_bounds
#print axioms complete_aspect_cover
end RepositoryQuotientAudit
