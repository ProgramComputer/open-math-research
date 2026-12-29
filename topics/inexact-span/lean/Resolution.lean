import Span
import Profiles
import OracleSmooth
import Minimize

/-! Choose the hard function and the oracle before considering any trajectory. -/
noncomputable section
namespace Inexact
open scoped RealInnerProductSpace

lemma at_zero {d : ℕ} {κ : ℝ} {f : E d → ℝ} (h : Smooth κ 0 f) (x y z : E d)
    (hz : Subgrad f x z) :
    f y ≤ f x + ⟪z,y-x⟫ + κ * ‖y-x‖^2 / 2 := by
  by_contra! hh
  have hi := h x y z hz _ (half_pos (sub_pos.mpr hh))
  rw [Real.rpow_zero, mul_one] at hi
  linarith

theorem resolution : Claim := by
  refine ⟨loss,loss_tendsto_one,?_⟩
  intro κ D q hκ hD hq hq' N d hd x₀
  let e : Fin (N+1) ↪ Fin d := Fin.castLEEmb hd
  obtain ⟨a,b,t,_,_,ht,hgap,hbound,hrel,hcost⟩ :=
    exists_profile κ D q N hκ hD hq hq'
  obtain ⟨xstar,hzero,hmin,hdist⟩ := exists_minimizer e a b t x₀ hD ht hrel
  have hs := value_smooth e a b t x₀ (q := q) hκ (fun i => hbound i.val)
  choose g hg hfirst using fun x => select_oracle e x₀ x a ht hgap
  refine ⟨value e a b t x₀,g,xstar,value_convex _ _ _ _ _,hs,hg,hmin,hdist,?_,?_⟩
  · intro h
    subst q
    exact at_zero hs
  · intro x hx
    rw [hzero,sub_zero]
    exact hcost.trans (last_cost a b t (follows_tail hfirst hx N le_rfl))

#print axioms Inexact.resolution
end Inexact
