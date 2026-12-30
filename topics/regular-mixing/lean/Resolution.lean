import UniformOptimum
import BoundedMeans

noncomputable section
namespace AverageControl
open Finset IndependentRegular

/-- Pass from the uniform prefix estimates to the actual expected
average-reward criterion. This proof uses positive horizons throughout. -/
theorem resolution : AverageControl.Claim := by
  intro P r hP hc
  obtain ⟨w, θ, g, h0, h1, hw, hr, he⟩ := IndependentRegular.resolution P r hP hc
  refine ⟨w, θ, g, h0, h1, hw, hr, he, fun p hp hp' => ?_⟩
  have approx (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      g-ε < average P r w p n ∧ ∀ v, average P r v p n < g+ε := by
    have hd : 0 < ε/2 := by linarith
    obtain ⟨B, hB⟩ := he (ε/2) hd
    obtain ⟨K, hK⟩ := exists_nat_gt (B/(ε/2))
    refine ⟨K+1, fun n hn => ?_⟩
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hk : (K : ℝ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
    have hb := (div_lt_iff₀ hd).mp (hK.trans_le hk)
    obtain ⟨hl, hu⟩ := hB p hp hp' n
    constructor
    · exact (lt_div_iff₀ hn').mpr (by linarith)
    · intro v
      exact (div_lt_iff₀ hn').mpr (by linarith [hu v])
  have convergence (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |average P r w p n - g| < ε := by
    obtain ⟨N, hn⟩ := approx ε hε
    refine ⟨N, fun n h => ?_⟩
    rw [abs_lt]
    constructor <;> linarith [(hn n h).1, (hn n h).2 w]
  let lowers (v : Schedule) := {y : ℝ | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → y ≤ average P r v p n}
  have nonempty (v : Schedule) : (lowers v).Nonempty := by
    obtain ⟨y, hy⟩ := floor_total hP r hp hp'
    refine ⟨y, 1, fun n hn => ?_⟩
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact (le_div_iff₀ hn').mpr (by linarith [hy v n])
  have upper (v : Schedule) (y : ℝ) (hy : y ∈ lowers v) : y ≤ g := by
    obtain ⟨M, hm⟩ := hy
    by_contra! h
    obtain ⟨N, hn⟩ := approx (y-g) (sub_pos.mpr h)
    linarith [hm (max M N) (le_max_left _ _), (hn (max M N) (le_max_right _ _)).2 v]
  have opt (v : Schedule) : liminf (average P r v p) ≤ g :=
    csSup_le (nonempty v) (upper v)
  refine ⟨convergence, le_antisymm (opt w) ?_, opt⟩
  change g ≤ sSup (lowers w)
  by_contra! h
  let δ := (g-sSup (lowers w))/2
  obtain ⟨N, hn⟩ := approx δ (by unfold δ; linarith)
  have hm : g-δ ∈ lowers w := ⟨N, fun n hN => (hn n hN).1.le⟩
  have he' := le_csSup (show BddAbove (lowers w) from ⟨g, upper w⟩) hm
  unfold δ at he'
  linarith

#print axioms AverageControl.resolution

end AverageControl
end
