import FacilityClaim
import Coefficients
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod

/-! Choosing one or two sites. Every tie is broken by a fixed function
of the representative's position and the menu. -/
noncomputable section
namespace TwoFacility.Game

variable {I C X : Type} [DecidableEq I] (G : Game I C X)

def term (x : I → X) (j : I) (u : C) : ℝ := G.dist (x j) (G.site u)
def part (S : Finset I) (x : I → X) (u : C) : ℝ := ∑ i ∈ S, G.term x i u

lemma term_nonneg (x : I → X) (j : I) (u : C) : 0 ≤ G.term x j u := G.nd _ _

lemma part_nonneg (S : Finset I) (x : I → X) (u : C) : 0 ≤ G.part S x u :=
  Finset.sum_nonneg fun i _ => G.term_nonneg x i u

lemma social_eq (x : I → X) (o : Outcome C) :
    G.social x o = G.part G.A x o.val.1 + G.part G.B x o.val.2 +
      G.part G.D x o.val.1 + G.part G.D x o.val.2 := rfl

lemma social_nonneg (x : I → X) (o : Outcome C) : 0 ≤ G.social x o := by
  rw [G.social_eq]
  exact add_nonneg (add_nonneg (add_nonneg (G.part_nonneg _ _ _) (G.part_nonneg _ _ _))
    (G.part_nonneg _ _ _)) (G.part_nonneg _ _ _)

section
variable [Fintype C]
private lemma hasFirst (v : X) : ∃ t : C, ∀ u : C,
    G.dist v (G.site t) ≤ G.dist v (G.site u) := by
  obtain ⟨a,b,_⟩ := G.two
  obtain ⟨t, _, ht⟩ := Finset.exists_min_image (Finset.univ : Finset C)
    (fun u => G.dist v (G.site u)) ⟨a, Finset.mem_univ _⟩
  exact ⟨t, fun u => ht u (Finset.mem_univ _)⟩

def nearest (v : X) := (G.hasFirst v).choose

lemma nearest_le (v : X) (u : C) :
    G.dist v (G.site (G.nearest v)) ≤ G.dist v (G.site u) :=
  (G.hasFirst v).choose_spec u

private lemma hasNext (v : X) (t : C) : ∃ w : C, t ≠ w ∧ ∀ u : C, t ≠ u →
    G.dist v (G.site w) ≤ G.dist v (G.site u) := by
  classical
  let S := (Finset.univ : Finset C).erase t
  have hs : S.Nonempty := by
    obtain ⟨a,b,hab⟩ := G.two
    by_cases h : a = t
    · subst t
      exact ⟨b, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩⟩
    · exact ⟨a, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩
  obtain ⟨w, hw, ht⟩ := Finset.exists_min_image S (fun u => G.dist v (G.site u)) hs
  exact ⟨w, (Finset.mem_erase.mp hw).1.symm,
    fun u h => ht u (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩)⟩

def nextSite (v : X) (t : C) := (G.hasNext v t).choose

lemma next_ne (v : X) (t : C) : t ≠ G.nextSite v t := (G.hasNext v t).choose_spec.1

lemma next_le (v : X) (t u : C) (h : t ≠ u) :
    G.dist v (G.site (G.nextSite v t)) ≤ G.dist v (G.site u) :=
  (G.hasNext v t).choose_spec.2 u h

def serialAt (v w : X) : Outcome C :=
  ⟨(G.nearest v, G.nextSite w (G.nearest v)), G.next_ne _ _⟩

def pairAt (v : X) : Outcome C := G.serialAt v v

lemma pair_le (v : X) (o : Outcome C) :
    G.dist v (G.site (G.pairAt v).val.1) + G.dist v (G.site (G.pairAt v).val.2) ≤
    G.dist v (G.site o.val.1) + G.dist v (G.site o.val.2) := by
  change G.dist v (G.site (G.nearest v)) +
    G.dist v (G.site (G.nextSite v (G.nearest v))) ≤ _
  by_cases h : G.nearest v = o.val.2
  · have h' : G.nearest v ≠ o.val.1 := by rw [h]; exact o.property.symm
    rw [add_comm (G.dist v (G.site o.val.1))]
    exact add_le_add (G.nearest_le _ _) (G.next_le _ _ _ h')
  · exact add_le_add (G.nearest_le _ _) (G.next_le _ _ _ h)

end

lemma term_change (x : I → X) (j : I) (u w : C) :
    G.term x j w ≤ G.term x j u + G.dist (G.site u) (G.site w) := G.tri _ _ _

lemma via (x : I → X) (j : I) (u w : C) :
    G.dist (G.site u) (G.site w) ≤ G.term x j u + G.term x j w := by
  unfold term
  rw [G.symm (x j) (G.site u)]
  exact G.tri _ _ _

lemma part_change (S : Finset I) (x : I → X) (u w : C) :
    G.part S x w ≤ G.part S x u + S.card * G.dist (G.site u) (G.site w) := by
  have h := Finset.sum_le_sum (s := S) (fun j _ => G.term_change x j u w)
  simpa [part, Finset.sum_add_distrib, nsmul_eq_mul] using h

end TwoFacility.Game
end
