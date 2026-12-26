import SQuestion
import SEndpoints

/-!
# A lower bound for the least optimal history

The sharp-grid construction gives a common maximum and a finite history
realizing it. A fixed history whose supremum equals this maximum must
therefore satisfy the two endpoint tests.
-/

noncomputable section
namespace Threshold
open Polynomial

private theorem sharp_history {r : ℝ} {k p : ℕ} {w : Fin k → ℝ} {H : ℝ[X]}
    (g : SharpGrid r (p+1) k w H) (he : Even (p+1)) :
    (∃ l : ℕ, IsLeast (optimalHistories p) l) ∧
    ∀ l ∈ optimalHistories p, Feasible 2 l p r := by
  have hi (l : ℕ) :
      r ∈ upperBounds (insert 0 {t | 0 < t ∧ PolyFeasible 2 l p t}) := by
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ⟨ht,h⟩
    · exact g.positive.le
    · exact g.explicit_upper he ((lp_iff_feasible ht).mp ((polyFeasible_iff_lp ht).mp h))
  have hu (l : ℕ) : polyR 2 l p ≤ r :=
    csSup_le (Set.insert_nonempty _ _) (hi l)
  have hlo : r ≤ polyR 2 (k+1) p := by
    apply le_csSup (show BddAbove _ from ⟨r,hi (k+1)⟩)
    exact Set.mem_insert_iff.mpr (.inr ⟨g.positive, (polyFeasible_iff_lp g.positive).mpr
      ((lp_iff_feasible g.positive).mpr ((g.rule.explicit_lower g.positive).pad (by omega)))⟩)
  have hex : (optimalHistories p).Nonempty :=
    ⟨k+1,Nat.succ_pos _,fun l _ => (hu l).trans hlo⟩
  refine ⟨⟨_, Nat.sInf_mem hex, fun _ h => Nat.sInf_le h⟩,?_⟩
  intro l h
  exact feasible_fixed g.positive ((hu l).antisymm (hlo.trans (h.2 (k+1) (by omega))))

theorem history_obstruction : HistoryObstruction := by
  have bound (m : ℕ) (hm : 256 ≤ m) :
      ∃ k : ℕ, IsLeast (optimalHistories (2*m-1)) k ∧ 25 * m^2 < 24 * k := by
    have he : Even (2*m-1+1) := by rw [Nat.even_iff]; omega
    obtain ⟨r,k,w,H,g⟩ := sharp_grid (by omega) he
    obtain ⟨⟨l,hl⟩,hf⟩ := sharp_history g he
    exact ⟨l,hl,g.history_bound hm (hf l hl.1)⟩
  refine ⟨bound,fun h => ?_⟩
  obtain ⟨k,hk,hl⟩ := bound 256 le_rfl
  have he := hk.unique (h 256 (by decide))
  rw [he] at hl
  norm_num at hl

#print axioms history_obstruction
end Threshold
