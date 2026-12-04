import CompleteAspectCover

set_option autoImplicit false
namespace RepositoryQuotientAudit

/-- The lower end of the archived interval includes the seam at four
when no adaptive row is available. The earlier theorem also covers that seam. -/
def physicalLower (k : ℕ) : ℕ :=
  max 251 (if k < 72 then 4*k else if k < 74 then 6*k+1 else if k < 79 then 7*k+1
    else if k < 87 then 8*k+1 else if k < 98 then 9*k+1 else 10*k+1)

def physicalUpper (k : ℕ) : ℕ := min 999 (13*k-1)

private theorem past_closed_band {a threshold n k : ℕ} (outside : coveredByAdaptive n k ≠ true)
    (band : (a,threshold) ∈ adaptiveThresholds) (hk : threshold ≤ k) (hl : a*k ≤ n) : (a+1)*k < n := by
  by_contra! h
  exact outside (List.any_eq_true.mpr ⟨(a,threshold),band,decide_eq_true ⟨hk,hl,h⟩⟩)

theorem physical_interval_of_residual {n k : ℕ} (h : PhysicalResidual n k) :
    physicalLower k ≤ n ∧ n ≤ physicalUpper k := by
  obtain ⟨hn,hN,hlo,hhi,hout⟩ := h
  refine ⟨max_le hn ?_, le_min (by omega) (by omega)⟩
  split_ifs with h72 h74 h79 h87 h98
  · exact hlo.le
  all_goals
    have h5 := past_closed_band (a:=4) (threshold:=72) hout (by decide) (by omega) hlo.le
    have h6 := past_closed_band (a:=5) (threshold:=72) hout (by decide) (by omega) h5.le
  · omega
  all_goals have h7 := past_closed_band (a:=6) (threshold:=74) hout (by decide) (by omega) h6.le
  · omega
  all_goals have h8 := past_closed_band (a:=7) (threshold:=79) hout (by decide) (by omega) h7.le
  · omega
  all_goals have h9 := past_closed_band (a:=8) (threshold:=87) hout (by decide) (by omega) h8.le
  · omega
  have := past_closed_band (a:=9) (threshold:=98) hout (by decide) (by omega) h9.le
  omega

theorem physical_residual_of_intervals {P : ℕ → ℕ → Prop}
    (intervals : ∀ {n k}, 20 ≤ k → k ≤ 99 → physicalLower k ≤ n → n ≤ physicalUpper k → P n k)
    {n k : ℕ} (hr : PhysicalResidual n k) : P n k := by
  obtain ⟨hk,hK⟩ := physical_cutoff_bounds hr
  obtain ⟨hlo,hhi⟩ := physical_interval_of_residual hr
  exact intervals hk hK hlo hhi

#print axioms physical_interval_of_residual
#print axioms physical_residual_of_intervals
end RepositoryQuotientAudit
