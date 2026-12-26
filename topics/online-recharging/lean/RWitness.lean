import RPieces

/-! A finite set of paths detects all infeasible factors at once.
Maximizing over those paths selects one chain for the lower bound. -/
noncomputable section
namespace Recharge
open Test

variable {p : Box} {g : Goal} {d : Path}

lemma probes_all (g : Goal) (s : List Test) (hs : ∀ z ∈ s, z ∈ checks p p.n) :
    ∃ l : List Path, (∀ x ∈ l, Allowed p x ∧ Grid p x) ∧
      ∀ c : ℝ, (∀ x ∈ l, factor p g x ≤ c) →
        ∀ z ∈ s, ∀ x, Allowed p x → num p g z x ≤ c * den p g z x := by
  induction s with
  | nil => exact ⟨[],by simp⟩
  | cons a s ih =>
    obtain ⟨l,hl,h⟩ := ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))
    have ha := hs a (List.mem_cons_self ..)
    obtain ⟨m,hm,k⟩ := finite_test g ha
    refine ⟨l ++ m,?_,?_⟩
    · intro x hx
      exact (List.mem_append.mp hx).elim (hl x) (hm x)
    intro c hc z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · apply k
      intro x hx
      exact (factor_bound.mp (hc _ (List.mem_append_right _ hx))).2 _ ha
    · exact h c (fun x hx => hc _ (List.mem_append_left _ hx)) z hz

lemma finite_game (p : Box) (g : Goal) :
    ∃ l : List Path, (∀ x ∈ l, Allowed p x ∧ Grid p x) ∧
      ∀ c, Possible p g c ↔ ∀ x ∈ l, factor p g x ≤ c := by
  obtain ⟨l,hl,h⟩ := probes_all (p:=p) g (checks p p.n) (fun _ e => e)
  refine ⟨p.lo :: l,?_,?_⟩
  · exact List.forall_mem_cons.mpr ⟨⟨lower_allowed p,Grid.low p⟩,hl⟩
  intro c
  rw [possible_iff,List.forall_mem_cons]
  refine ⟨fun hh => ⟨hh _ (lower_allowed p),fun x hx => hh x (hl x hx).1⟩,?_⟩
  exact fun hh x hx =>
    factor_bound.mpr ⟨(factor_bound.mp hh.1).1,fun z hz => h _ hh.2 z hz x hx⟩


lemma best (g : Goal) (l : List Path) (hl : ∀ x ∈ l, Allowed p x ∧ Grid p x) :
    ∃ d, (Allowed p d ∧ Grid p d) ∧ ∀ x ∈ l, factor p g x ≤ factor p g d := by
  induction l with
  | nil => exact ⟨p.lo,⟨lower_allowed p,Grid.low p⟩,by simp⟩
  | cons a l ih =>
    obtain ⟨d,hd,h⟩ := ih (fun _ e => hl _ (List.mem_cons_of_mem _ e))
    rcases le_total (factor p g a) (factor p g d) with u|v
    · exact ⟨d,hd,List.forall_mem_cons.mpr ⟨u,h⟩⟩
    · exact ⟨a,hl _ (List.mem_cons_self ..),List.forall_mem_cons.mpr
        ⟨le_rfl,fun _ e => (h _ e).trans v⟩⟩

lemma attaining (p : Box) (g : Goal) :
    ∃ d, (Allowed p d ∧ Grid p d) ∧ Possible p g (factor p g d) := by
  obtain ⟨l,hl,h⟩ := finite_game p g
  obtain ⟨d,hd,k⟩ := best g l hl
  exact ⟨d,hd,(h _).mpr k⟩

theorem optimality (p : Box) (g : Goal) :
    ∃ v d, Allowed p d ∧ v ≤ (p.n : ℝ) ∧
      Wins p g v (policy p g v) ∧ IsLeast {c | Possible p g c} v ∧
      ∀ c, Possible p g c ↔ Chain p g d c := by
  obtain ⟨d,⟨hd,_⟩,h⟩ := attaining p g
  refine ⟨factor p g d,d,hd,possible_iff.mp ⟨_,horizon_wins p g⟩ d hd,
    (greedy_iff ..).mp h,⟨h,fun _ hc => possible_iff.mp hc d hd⟩,fun c =>
    ⟨wins_chain hd,fun ch => ?_⟩⟩
  have a := factor_iff.mpr ⟨ch.1,chain_feasible hd ch⟩
  exact possible_iff.mpr fun x hx => (possible_iff.mp h x hx).trans a

end Recharge
