import RmDynModel

/-!
The entry e in a raw cell is the number of *subsequent* unavailable
slots. The corresponding duration is e+1. No upper bound on e.
-/
noncomputable section
namespace Reuse
open scoped Classical
variable {V : Type} {n : ℕ}

abbrev Raw (V : Type) (n : ℕ) := V → Fin n → ℕ
abbrev Plan (V : Type) (n : ℕ) := Raw V n → V → Fin n → Prop

def clip (n d : ℕ) : Fin (n+1) := ⟨min n d, by omega⟩
def cap (ω : Raw V n) : Table V n := fun v t => clip n (ω v t)

/-- Event probabilities of a table of independent, fresh cell draws.
Independence is required only for the observable horizon categories of
a cell, against any event determined by the other raw cells. -/
structure RawLaw (I : Instance V n) where
  pr : (Raw V n → Prop) → ℝ
  nn : ∀ E, 0 ≤ pr E
  total : pr (fun _ => True) = 1
  empty : pr (fun _ => False) = 0
  union : ∀ E F, (∀ ω, E ω → F ω → False) → pr (fun ω => E ω ∨ F ω) = pr E + pr F
  fresh : ∀ (v : V) (t : Fin n) (E : Raw V n → Prop),
    (∀ ω η, (∀ w s, w ≠ v ∨ s ≠ t → ω w s = η w s) → (E ω ↔ E η)) →
    ∀ d, pr (fun ω => E ω ∧ cap ω v t = d) = pr E * (I.p v).p d

structure Admissible (I : Instance V n) (P : Plan V n) : Prop where
  comp : ∀ ω v t, P ω v t → I.compatible v t
  one : ∀ ω v w t, P ω v t → P ω w t → v = w
  free : ∀ ω v t, P ω v t → ¬ ∃ s, s < t ∧ P ω v s ∧ t.val ≤ s.val + ω v s
  causal : ∀ ω η t, (∀ v s, s < t → P ω v s → ω v s = η v s) →
    ∀ v, P ω v t ↔ P η v t

namespace RawLaw
variable {I : Instance V n} (L : RawLaw I)
def visits (P : Plan V n) (v : V) (t : Fin n) := L.pr (fun ω => P ω v t)
def earned [Fintype V] (P : Plan V n) := reward I.c (L.visits P)
end RawLaw

namespace Instance
variable {R : Type} [Fintype R] [Fintype V] [LinearOrder V] (I : Instance V n)
def run (D : RankKit R) (r : V → R) : Plan V n :=
  fun ω => I.greedy D r (cap ω)
end Instance
end Reuse
