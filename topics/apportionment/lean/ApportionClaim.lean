import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin

/-! The last question of §6 of Aziz, Mackenzie and Suzuki, arXiv:2609.27956v1,
in the setting of quota and ex-ante proportionality from §3.1.
We restrict the inputs to six parties with strictly positive integral votes. -/
namespace Apportion
noncomputable section

abbrev Party := Fin 6
abbrev Profile := Party → ℕ

/-- An arbitrary finite probability distribution. Allocations at house size h belong
to the finite box with coordinates from 0 through h. The same holds for pairs. -/
structure Lottery (α : Type) where
  support : Finset α
  weight : α → ℝ
  nonneg : ∀ x ∈ support, 0 ≤ weight x
  mass : ∑ x ∈ support, weight x = 1

def avg {α : Type} (L : Lottery α) (f : α → ℝ) : ℝ :=
  ∑ x ∈ L.support, L.weight x * f x

def total (x : Profile) : ℕ := ∑ i, x i

def seats (S : Finset Party) (x : Profile) : ℕ := ∑ i ∈ S, x i

def tail (L : Lottery Profile) (S : Finset Party) (k : ℕ) : ℝ :=
  avg L fun x => if k ≤ seats S x then 1 else 0

def Positive (w : Profile) : Prop := ∀ i, 0 < w i

/-- Since x i is integral, strict distance less than one from the quota means
floor or ceiling, with a unique choice at an integer. Clear the vote denominator. -/
def Quota (w : Profile) (h : ℕ) (x : Profile) : Prop :=
  total x = h ∧ ∀ i, total w * x i < h * w i + total w ∧
    h * w i < total w * x i + total w

def Valid (L : Lottery Profile) (w : Profile) (h : ℕ) : Prop :=
  (∀ x ∈ L.support, Quota w h x) ∧
    ∀ i, (total w : ℝ) * avg L (fun x => (x i : ℝ)) = (h : ℝ) * (w i : ℝ)

/-- Equal expectations for all test functions specify each marginal.
The joint lottery may depend on the votes and the two adjacent house sizes. -/
def Coupled (L M : Lottery Profile) : Prop :=
  ∃ J : Lottery (Profile × Profile),
    (∀ f, avg J (fun p => f p.1) = avg L f) ∧
    (∀ f, avg J (fun p => f p.2) = avg M f) ∧
    ∀ p ∈ J.support, total p.2 = total p.1 + 1 ∧ ∀ i, p.1 i ≤ p.2 i

/-- Definition 3.4 compares standard quotas at a common positive house size.
Cross multiplication avoids floor and division conventions. -/
def Favors (S : Finset Party) (v w : Profile) : Prop :=
  ∀ i, (i ∈ S → v i * total w ≤ w i * total v) ∧
    (i ∉ S → w i * total v ≤ v i * total w)

def Claim : Prop :=
  ¬ ∃ A : Profile → ℕ → Lottery Profile,
    (∀ v, Positive v → ∀ h, 0 < h → Valid (A v h) v h) ∧
    (∀ v, Positive v → ∀ h, 0 < h → Coupled (A v h) (A v (h+1))) ∧
    (∀ v w, Positive v → Positive w → ∀ h, 0 < h →
      ∀ S, Favors S v w → ∀ k, tail (A v h) S k ≤ tail (A w h) S k)

end
end Apportion
