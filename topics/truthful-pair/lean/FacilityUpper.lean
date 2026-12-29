import FacilityBoundary
import FacilityTwo
import FacilityMixed

/-! Exact upper guarantee. The public approval cardinalities decide which
family of deterministic strategyproof rules to use. -/
noncomputable section
namespace TwoFacility.Game
variable {I C X : Type} [DecidableEq I] [Fintype C] (G : Game I C X)

theorem upper (hn : 2 ≤ G.pop) : G.Achieves (factor G.pop) := by
  have he : G.pop = G.A.card + G.B.card + G.D.card := rfl
  have hs : G.swapGame.pop = G.pop := by
    change G.B.card + G.A.card + G.D.card = _
    omega
  by_cases hD : G.D.card = 0
  · have hd := Finset.card_eq_zero.mp hD
    by_cases hB : G.B.card = 0
    · exact G.all_A (Finset.card_eq_zero.mp hB) hd hn
    by_cases hA : G.A.card = 0
    · apply G.achieve_swap
      rw [← hs]
      exact G.swapGame.all_A (Finset.card_eq_zero.mp hA) hd (by omega)
    exact G.upper_singles (by omega) (by omega) hd
  by_cases h3 : 3 ≤ G.pop
  · exact G.upper_mixed h3 (by omega)
  by_cases hA : G.A.card = 0
  · by_cases hB : G.B.card = 0
    · exact G.all_D (Finset.card_eq_zero.mp hA) (Finset.card_eq_zero.mp hB) hn
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (show G.B.card = 1 by omega)
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show G.D.card = 1 by omega)
    apply G.achieve_swap
    rw [← hs]
    exact G.swapGame.mixed_two hi (Finset.card_eq_zero.mp hA) hj
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (show G.A.card = 1 by omega)
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show G.D.card = 1 by omega)
  exact G.mixed_two hi (Finset.card_eq_zero.mp (by omega)) hj

end TwoFacility.Game
end
