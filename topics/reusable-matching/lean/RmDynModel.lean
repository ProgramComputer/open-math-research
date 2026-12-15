import RmModel

/-! The instance, causal benchmark and priority policy. Time slots are zero-indexed.
A cell value d records duration d.val + 1. At the moment of choosing a resource, only
the cells of earlier assignments have been seen. -/

noncomputable section
namespace Reuse
open scoped Classical

structure Law (S : Type) [Fintype S] where
  p : S → ℝ
  nn : ∀ i, 0 ≤ p i
  norm : ∑ i, p i = 1

namespace Law
variable {S I : Type} [Fintype S] [Fintype I]

def avg (L : Law S) (f : S → ℝ) : ℝ := ∑ x, L.p x * f x

def product [DecidableEq I] (L : I → Law S) : Law (I → S) where
  p := fun r => ∏ i, (L i).p (r i)
  nn := fun _ => Finset.prod_nonneg fun i _ => (L i).nn _
  norm := by
    rw [← Fintype.prod_sum (fun i j => (L i).p j)]
    simp [Law.norm]
end Law

structure Instance (V : Type) (n : ℕ) where
  compatible : V → Fin n → Prop
  p : V → Law (Fin (n+1))
  c : V → ℝ
  cn : ∀ v, 0 ≤ c v

abbrev Table (V : Type) (n : ℕ) := V → Fin n → Fin (n+1)
abbrev Assign (V : Type) (n : ℕ) := Table V n → V → Fin n → Prop

namespace Instance
variable {V R : Type} {n : ℕ} (I : Instance V n)

/-- The use made at s has not yet returned at t. -/
def busy (P : Assign V n) (ω : Table V n) (v : V) (t : Fin n) : Prop :=
  ∃ s, s < t ∧ P ω v s ∧ t.val ≤ s.val + (ω v s).val

/-- Feasible nonanticipatory policy on the full instance, for a fixed random seed. -/
structure Valid (P : Assign V n) : Prop where
  comp : ∀ ω v t, P ω v t → I.compatible v t
  one : ∀ ω v w t, P ω v t → P ω w t → v = w
  free : ∀ ω v t, P ω v t → ¬ busy P ω v t
  causal : ∀ ω η t, (∀ v s, s < t → P ω v s → ω v s = η v s) →
    ∀ v, P ω v t ↔ P η v t

variable [Fintype V] [LinearOrder V] [Fintype R]

def row (v : V) : Law (Fin n → Fin (n+1)) := Law.product (fun _ => I.p v)
def table : Law (Table V n) := Law.product I.row

def payoff (P : Assign V n) (ω : Table V n) : ℝ :=
  ∑ u, ∑ t, I.c u * (if P ω u t then 1 else 0)

def marginal (P : Assign V n) (v : V) (t : Fin n) : ℝ :=
  I.table.avg (fun ω => if P ω v t then 1 else 0)

/-- Select the highest priority free compatible resource at each slot, if any. -/
def greedy (D : RankKit R) (r : V → R) (ω : Table V n) (v : V) (t : Fin n) : Prop :=
  let ok := fun w => I.compatible w t ∧
    ¬ ∃ s : Fin n, ∃ _hs : s < t, greedy D r ω w s ∧ t.val ≤ s.val + (ω w s).val
  ok v ∧ ¬ ∃ w, D.before I.c r w v ∧ ok w
termination_by t.val
decreasing_by exact _hs

end Instance
end Reuse
