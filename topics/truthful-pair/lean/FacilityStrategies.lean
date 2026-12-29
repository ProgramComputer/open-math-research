import FacilitySites
import Bundle

noncomputable section
namespace TwoFacility.Game

variable {I C X : Type} [DecidableEq I] (G : Game I C X)

def reversePair (o : Outcome C) : Outcome C :=
  ⟨(o.val.2, o.val.1), o.property.symm⟩

def swapGame : Game I C X := { G with
  A := G.B
  B := G.A
  ab := G.ab.symm
  ad := G.bd
  bd := G.ad }

lemma swap_social (x : I → X) (o : Outcome C) :
    G.swapGame.social x o = G.social x (reversePair o) := by
  simp only [social, swapGame, reversePair]
  ring

lemma swap_cost (i : I) (v : X) (o : Outcome C) :
    G.swapGame.cost i v o = G.cost i v (reversePair o) := by
  unfold cost swapGame reversePair
  exact add_comm _ _

lemma at_A {i : I} (h : i ∈ G.A) (v : X) (o : Outcome C) :
    G.cost i v o = G.dist v (G.site o.val.1) := by
  have hb := Finset.disjoint_left.mp G.ab h
  have hd := Finset.disjoint_left.mp G.ad h
  simp [cost, h, hb, hd]

lemma at_D {i : I} (h : i ∈ G.D) (v : X) (o : Outcome C) :
    G.cost i v o = G.dist v (G.site o.val.1) + G.dist v (G.site o.val.2) := by
  simp [cost, h]

section
variable [Fintype C]
lemma serial_SP (i j : I) (hi : i ∈ G.A) (hj : j ∈ G.B ∪ G.D) :
    G.SP (fun x => G.serialAt (x i) (x j)) := by
  intro x y k h
  by_cases hik : i = k
  · subst k
    rw [G.at_A hi, G.at_A hi]
    exact G.nearest_le _ _
  dsimp only
  rw [h i hik]
  by_cases hjk : j = k
  · subst k
    have he := Finset.mem_union.mp hj
    unfold cost
    rw [ite_eq_left he, ite_eq_left he]
    exact add_le_add le_rfl (G.next_le _ _ _ (G.next_ne _ _))
  rw [h j hjk]

lemma pair_SP (i : I) (hi : i ∈ G.D) :
    G.SP (fun x => G.pairAt (x i)) := by
  intro x y k h
  by_cases hik : i = k
  · subst k
    rw [G.at_D hi, G.at_D hi]
    exact G.pair_le _ _
  dsimp only
  rw [h i hik]

lemma reverse_pair_SP (i : I) (hi : i ∈ G.D) :
    G.SP (fun x => reversePair (G.pairAt (x i))) := by
  intro x y k h
  rw [← G.swap_cost, ← G.swap_cost]
  exact G.swapGame.pair_SP i hi x y k h

lemma first_SP (i : I) (hi : i ∈ G.A) :
    G.SP (fun x => G.pairAt (x i)) := by
  intro x y k h
  by_cases hik : i = k
  · subst k
    rw [G.at_A hi, G.at_A hi]
    exact G.nearest_le _ _
  dsimp only
  rw [h i hik]

end

lemma bundle_swap {W : ℝ} {f : (I → X) → Outcome C → ℝ}
    (b : G.swapGame.Bundle W f) : G.Bundle W (fun x o => f x (reversePair o)) := by
  obtain ⟨J,s,w,m,hs,hw,hm⟩ := b
  refine ⟨J,s,w,fun j x => reversePair (m j x),?_,hw,?_⟩
  · intro i hi
    refine ⟨(hs i hi).1, ?_⟩
    intro x y j h
    rw [← G.swap_cost, ← G.swap_cost]
    exact (hs i hi).2 x y j h
  · intro x o
    simp only [← G.swap_social]
    exact hm x (reversePair o)

end TwoFacility.Game
end
