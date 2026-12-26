import RWitness

/-! Rational inputs give rational probes, ratios and actions. -/
noncomputable section
namespace Recharge
open Test

variable {p : Box} {d : Path} {f : Path → ℝ} {g : Goal}

lemma Split.some_form {U : Region} (s : Split p (fun V => Form p V f) U) (h : U d)
    (hd : Grid p d) : Known p (f d) := by
  induction s with
  | leaf a =>
    obtain ⟨a,_,ra,he⟩ := a
    rw [he d h]
    exact ra _ hd
  | branch _ _ _ _ l r =>
    exact (le_total _ _).elim (fun e => l ⟨h,e⟩) (fun e => r ⟨h,e⟩)

lemma PW.preserves (h : PW p f) : Preserves p f :=
  fun _ hd => (h (fun _ => True)).some_form trivial hd

lemma known_factor (g : Goal) (hd : Grid p d) : Known p (factor p g d) := by
  suffices ∀ l : List Test, (∀ z ∈ l, z ∈ checks p p.n) →
      Known p (big (fun z => num p g z d / den p g z d) 1 l) from
    this _ (fun _ h => h)
  intro l
  induction l with
  | nil => exact fun _ => Known.one
  | cons z l ih =>
    intro h
    have hz := h z (List.mem_cons_self ..)
    exact (((pw_num g hz).preserves d hd).div ((pw_den g hz).preserves d hd)).max
      (ih (fun _ e => h _ (List.mem_cons_of_mem _ e)))

lemma known_action {i : ℕ} {c : ℝ} (g : Goal) (hc : Known p c)
    (hd : ∀ j, j ≤ i → HasRat (d j)) : Known p (policy p g c d i) := by
  have gr : Grid p (finish p d i) := by
    intro j hj
    by_cases h : j ≤ i
    · simpa [finish,h] using (show Known p (d j) from fun _ => hd j h)
    · simpa [finish,h] using Grid.low p j hj
  have a : finish p (finish p d i) i = finish p d i := by
    funext j
    by_cases e : j ≤ i <;> simp [finish,e]
  have hv := (pw_value p i).preserves _ gr
  have hu := (pw_demand p i).preserves _ gr
  simp only [lowV,lowD,a] at hv hu
  cases g with
  | cost => exact hc.mul hv
  | saving => exact hu.sub ((hu.sub hv).div hc)


theorem rational_optimum : RationalOptimum := by
  intro p hp g
  obtain ⟨d,⟨hd,gd⟩,h⟩ := attaining p g
  obtain ⟨q,hq⟩ := known_factor g gd hp
  refine ⟨q,d,hd,gd.rational hp,?_⟩
  rw [hq]
  refine ⟨⟨h,fun _ hc => possible_iff.mp hc d hd⟩,fun c => ⟨wins_chain hd,fun ch => ?_⟩,
    (greedy_iff ..).mp h,fun _ _ _ hx => known_action g (known_factor g gd) hx hp⟩
  have a := factor_iff.mpr ⟨ch.1,chain_feasible hd ch⟩
  exact possible_iff.mpr fun x hx => (possible_iff.mp h x hx).trans a

#print axioms rational_optimum
end Recharge
