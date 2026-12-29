import Aggregate
import Star

/-! Balance the approval counts, then choose the lengths so that the
strict gap from any smaller proposed factor survives the perturbation. -/

noncomputable section
namespace TwoFacility.Lower
open Geometry

theorem margin {r t : ℝ} (h : r < t) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/4 ∧ r * (1 + 2 * ε) < t := by
  by_cases hr : 0 < r
  · let ε := min (1/8 : ℝ) ((t-r)/(4*r))
    have hp : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr h) (by positivity))
    have hu : ε ≤ 1/8 := min_le_left _ _
    have ht : ε * (4*r) ≤ t-r := (le_div_iff₀ (by positivity : 0 < 4*r)).mp (min_le_right _ _)
    exact ⟨ε,hp,by linarith,by linarith⟩
  · exact ⟨1/8,by norm_num,by norm_num,by linarith⟩

theorem identity (n a b : ℕ) (ha : high n = a) (hb : low n = b)
    (hn : a+b = n) (hp : 0 < (a:ℝ)^2 + (b:ℝ)^2) :
    penalty a b = ((a:ℝ)^2 + (b:ℝ)^2) * factor n := by
  unfold factor halfFactor penalty
  rw [ha,hb,← hn,Nat.cast_add]
  field_simp
  ring

def starGame {ε : ℝ} (hp : 0 < ε) (hs : ε < 1/4) : Geometry Star.Point :=
  ⟨Star.dist ε,Star.leaf,Star.nd hp,Star.zero hp,Star.symm ε,Star.tri hp hs,Star.inj⟩

theorem star_data {ε : ℝ} (hp : 0 < ε) (hs : ε < 1/4) :
    StarData (starGame hp hs) Star.z ε :=
  ⟨Star.strict hp, Star.rich ε, Star.center ε, Star.one_le hp, Star.two_le hp,
    Star.center_lt hp, Star.leaf_lt hp⟩

theorem lower (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hr : r < factor n) :
    ∃ (I C X : Type) (_ : Fintype I) (_ : Fintype C) (_ : Fintype X)
      (di : DecidableEq I) (G : @Game I C X di),
      G.pop = n ∧ (∀ i, i ∈ G.A ∨ i ∈ G.B ∨ i ∈ G.D) ∧ ¬ G.Achieves r := by
  let a := (n+1)/2
  let b := n/2
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have he : a+b = n := by omega
  obtain ⟨ε,hp,hs,hε⟩ := margin hr
  let L := starGame hp hs
  refine ⟨Voters a b, C, Star.Point, inferInstance, inferInstance, inferInstance,
    inferInstance, L.game a b, L.pop.trans he, L.all, ?_⟩
  intro H
  have hd : 0 < (a:ℝ)^2 + (b:ℝ)^2 := by positivity
  have hu := L.combine_bound ha hb (star_data hp hs) H
  rw [identity n a b rfl rfl he hd] at hu
  exact (not_le_of_gt (mul_lt_mul_of_pos_left hε hd)) hu

end TwoFacility.Lower
end
