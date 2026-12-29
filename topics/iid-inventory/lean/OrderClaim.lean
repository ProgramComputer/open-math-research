import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Gallego and Scheller-Wolf (2000), §§2 and 6. The iid case of
Rossi, Chen and Tarim (2024), Definition 6.
All orders can be real. A policy tree selects its quantity before
demand, then follows the subtree for the observed demand. -/

namespace Inventory

inductive Plan : Nat → Type where
  | done : Plan 0
  | order {n : Nat} (q : ℝ) (usual rare : Plan n) : Plan (n+1)

open Plan
def legal : {n : Nat} → Plan n → Prop
  | _, done => True
  | _, order q a b => 0 ≤ q ∧ q ≤ 3 ∧ legal a ∧ legal b

noncomputable section

def purchase (q : ℝ) : ℝ := q + if q = 0 then 0 else 5

def penalty (s : ℝ) : ℝ := 2 * max s 0 + 17 * max (-s) 0

/-- Full backlogging. Each period has fresh demand 2 or 9, with
respective probabilities 24/25 and 1/25. Zero terminal value. -/
def cost : {n : Nat} → ℝ → Plan n → ℝ
  | _, _, done => 0
  | _, x, order q a b =>
    purchase q + (24 * (penalty (x+q-2) + cost (x+q-2) a) +
                        penalty (x+q-9) + cost (x+q-9) b) / 25

def root {n : Nat} : Plan (n+1) → ℝ
  | order q _ _ => q

def optimal (x : ℝ) (p : Plan 3) : Prop :=
  legal p ∧ ∀ r : Plan 3, legal r → cost x p ≤ cost x r

def orders (x : ℝ) : Prop := ∃ p : Plan 3, optimal x p ∧ 0 < root p

def continuousOrder : Prop := ∀ x y : ℝ, y < x → orders x → orders y

def band (i x : ℝ) : Prop := i - 1/2550 < x ∧ x < i + 1/2550

/-- The paper's G₃ at y is y plus the best attainable cost with
the first post-order inventory fixed at y and no initial ordering bill. -/
def postValue (y v : ℝ) : Prop :=
  ∃ p : Plan 3, legal p ∧ root p = 0 ∧ y + cost y p = v ∧
    ∀ r : Plan 3, legal r → root r = 0 → v ≤ y + cost y r

def drops : Prop :=
  ∃ a b c d : ℝ, postValue 2 a ∧ postValue 5 b ∧ postValue 3 c ∧ postValue 6 d ∧
    5 + b - a = 67/125 ∧ 5 + d - c = -1/25 ∧ d - c < b - a

def Claim : Prop :=
  (∀ x : ℝ, ∃ p : Plan 3, optimal x p) ∧
  (∀ x : ℝ, ∀ p : Plan 3, optimal x p →
    ((band 1 x ∨ band 3 x) → 0 < root p) ∧ (band 2 x → root p = 0)) ∧
  (∃ p : Plan 3, optimal 1 p ∧ root p = 3 ∧ cost 1 p = 641025/15625) ∧
  (∀ p : Plan 3, optimal 1 p → root p = 3) ∧
  (∀ p : Plan 3, optimal 3 p → root p = 3) ∧
  (∃ p : Plan 3, optimal 2 p ∧ root p = 0 ∧ cost 2 p = 624775/15625) ∧
  (∀ p : Plan 3, legal p → 0 < root p → 625400/15625 ≤ cost 2 p) ∧
  (∃ p : Plan 3, optimal 3 p ∧ root p = 3 ∧ cost 3 p = 553275/15625) ∧
  (∀ p : Plan 3, legal p → root p = 0 → 553900/15625 ≤ cost 3 p) ∧
  drops ∧ ¬ continuousOrder

end
end Inventory
