import NRepair

/-! On an instance with endpoint squared norm K above the benchmark, move
the three queries, shrink the output gradient, then enlarge all coordinates.
The enlargement outweighs the shrinkage uniformly for a fixed average. -/

noncomputable section
namespace Stationarity
open Average

variable {σ : Fin 4 → ℝ}

def factor (t : ℝ) : ℝ := (1-t/20)^2 / (1-t/10)^2

lemma improved (ht : 0 < time σ) (hlt : time σ ≤ q) : 1 < factor (time σ) := by
  unfold q at hlt
  have a : 0 < 1 - time σ/10 := by linarith
  have b : 1 - time σ/10 < 1 - time σ/20 := by linarith
  apply (one_lt_div (pow_pos a 2)).mpr
  nlinarith

theorem near (hs : Simplex σ) (hlt : time σ ≤ q)
    {K : ℝ} (ha : K ∈ GapsNorm 1 1 h (Last 3)) (hk : B < K) :
    factor (time σ) * K ∈ GapsNorm 1 1 h σ := by
  obtain ⟨d,hd,x,g,v,p,m,hz,ini,e⟩ := actual ha
  rw [e] at hk ⊢
  have bad : High x g v := ⟨p,m,hz,ini,hk⟩
  have hl : 0 < 1 - time σ/10 := by unfold q at hlt; linarith
  have y := dilate hd hs (corrected p σ) (bad.valid hs hlt).repaired hl (bad.saved hs hlt)
  convert y using 1
  simp only [factor,pg,show ¬3 < (3:ℕ) by decide, ↓reduceIte,Average.sq,dm,md]
  ring

end Stationarity
