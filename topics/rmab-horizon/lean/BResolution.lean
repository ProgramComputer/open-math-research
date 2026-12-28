import BClaim
import BDrift
import BArm
import BGain

/-! Enlarge the population after the horizon is fixed. The overlap
stays fixed while recovery becomes rarer than simultaneous demand. -/
noncomputable section
namespace Bandit

theorem resolution : Counterexample := by
  intro τ c hc
  obtain ⟨M, hM⟩ := exists_nat_gt (((τ : ℝ) / 2 + 160) * 21 * c * 4)
  have m : 0 < (M : ℝ) := lt_of_le_of_lt (by positivity) hM
  have m' := Nat.cast_pos.mp m
  let n := 2*M^2
  have hn : 0 < n := by unfold n; positivity
  let p := (1/2 : ℝ)^n
  have hp : 0 < p := by unfold p; positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let δ := p/32
  have hd : 0 < δ := by unfold δ; positivity
  have hu : δ ≤ 1/2 := by unfold δ; linarith
  have budget : (1 + 1/p) * δ ≤ 1/16 := by
    have h : 1 / p * p = 1 := div_mul_cancel₀ _ hp.ne'
    unfold δ
    linarith
  obtain ⟨hv, hmix, hlp⟩ := arm δ n hd hu
  refine ⟨M, δ, m', hd, hv, hmix, hlp, ?_⟩
  intro π hπ s hs
  have upper := gain_bound hn hv (potential n p) (potential_pos n hp)
    (drift hv hd hu hp rfl budget) π hπ s hs
  refine ⟨upper.1, ?_⟩
  intro g hg
  have hn1 : 0 ≤ (τ : ℝ) * c := by positivity
  have hpen : (τ : ℝ)/2 * 21 * c/M < 1/4 := (div_lt_iff₀ m).mpr (by linarith)
  have hseg : 160 * 21 * c/M < 1/4 := (div_lt_iff₀ m).mpr (by linarith)
  have h := upper.2 g hg
  exact ⟨h, by linarith, by linarith⟩

#print axioms resolution

end Bandit
