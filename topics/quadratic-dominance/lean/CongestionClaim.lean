import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! The quadratic case of the dominant-strategy question of Christodoulou
and Gairing, §5. Each action is the membership function of a resource set. -/
noncomputable section
namespace Congestion

abbrev Action (E : Type) := E → Bool
abbrev Profile (I E : Type) := I → Action E

structure Game (I E : Type) where
  allowed : I → Action E → Prop
  coeff : E → ℕ → ℝ
  nonneg : ∀ e j, coeff e j ≥ 0

variable {I E : Type}
def Legal (g : Game I E) (s : Profile I E) := ∀ i, g.allowed i (s i)
def bit (b : Bool) : ℝ := if b then 1 else 0

variable [Fintype I] [DecidableEq I] [Fintype E]

/-- Load seen by i if she chooses a resource, counting only the other
players from the given profile. Each coefficient multiplies one power. -/
def seen (s : Profile I E) (i : I) (e : E) :=
  1 + ∑ k ∈ Finset.univ.erase i, bit (s k e)

def cost (g : Game I E) (i : I) (a : Action E) (s : Profile I E) : ℝ :=
  ∑ e, bit (a e) * ∑ j ∈ Finset.range 3, g.coeff e j * seen s i e ^ j

def total (g : Game I E) (s : Profile I E) := ∑ i, cost g i (s i) s

def Dominant (g : Game I E) (D : Profile I E) : Prop :=
  Legal g D ∧ ∀ i s, Legal g s → ∀ a, g.allowed i a → cost g i (D i) s ≤ cost g i a s

def Attained (g : Game I E) : Prop :=
  ∃ D O, Dominant g D ∧ Legal g O ∧ 0 < total g O ∧
    (∀ s, Legal g s → total g O ≤ total g s) ∧
    6233467 * total g D = 13972870 * total g O

def Claim : Prop :=
  (∀ (P R : Type) [Fintype P] [DecidableEq P] [Fintype R] (g : Game P R) D O,
    Dominant g D → Legal g O → 6233467 * total g D ≤ 13972870 * total g O) ∧
  ∃ (R : Type) (f : Fintype R) (g : Game (Fin 326) R), @Attained (Fin 326) R _ _ f g

end Congestion
