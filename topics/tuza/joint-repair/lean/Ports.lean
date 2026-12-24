import Occupancies

/-!
Complementary face accounting for §6. Inputs are two outcomes, their
port occupancies and score bounds, and the defect estimate. The statement
keeps their choice inside the quantifier over the page replacements.

All individual costs and excesses are doubled, so the half-unit at
an unpaired root with one port and two fixed edges is represented by 1.
-/
namespace TuzaUniform.Switch

universe u v
variable {V : Type u} {R : Type v}

/-- Twice the cost in AaKanrui's RootData.cost. At a paired root this
includes every occupied port. Full occupancy adds 3 for either kind. -/
def twiceCost (paired : Bool) (outside chosen : Nat) : Nat :=
  (if paired then 2 * chosen else if outside + chosen = 1 then 2 else 0) +
  (if outside + chosen = 3 then 3 else 0)

def doublePort (paired : Bool) (ports : Nat) : Nat :=
  if paired = false ∧ ports = 2 then 1 else 0

def defect (paired : Bool) (ports chosen : Nat) : Nat :=
  if paired = false ∧ ports = 2 ∧ chosen = 1 then 1 else 0

def pairedFull (paired : Bool) (outside chosen : Nat) : Nat :=
  if paired = true ∧ outside + chosen = 3 then 1 else 0

/-- Exact local identity. The paired full-occupancy terms and any saving
in the defect bound can be dropped after summation. -/
theorem port_identity (paired : Bool) (ports outside a b : Nat)
    (fixedPos : 1 ≤ outside) (room : outside + ports ≤ 3) (rev : a + b = ports) :
    2 * ports + twiceExcess paired ports outside + doublePort paired ports +
      3 * (pairedFull paired outside a + pairedFull paired outside b) =
    twiceCost paired outside a + twiceCost paired outside b + 5 * defect paired ports a := by
  cases paired <;>
    simp [twiceCost, twiceExcess, doublePort, defect, pairedFull] <;> grind

/-- The two outcomes have complementary port counts. Each has a doubled
cost sum bounded by the original face score, and at most one fifth of
the unpaired two-port roots are defective. -/
structure Complementary (roots : List R) (paired : R → Bool) (ports outside : R → Nat)
    (score : Nat) where
  left : R → Nat
  right : R → Nat
  complementary : ∀ r, left r + right r = ports r
  leftCost : total roots (fun r => twiceCost (paired r) (outside r) (left r)) ≤ score
  rightCost : total roots (fun r => twiceCost (paired r) (outside r) (right r)) ≤ score
  bad : 5 * total roots (fun r => defect (paired r) (ports r) (left r)) ≤
    total roots (fun r => doublePort (paired r) (ports r))

namespace Replacements
variable (A : Replacements V R)

abbrev Faces (roots : List R) (bits : V → Bool) (score : Nat) :=
  Complementary roots A.paired A.ports (A.after bits) score

/-- The excess from one admissible replacement set, paid by its own
pair of complementary outcomes. Here score is 2v + 2cᵤ + 3c₃. -/
theorem excess_bound {roots : List R} {bits : V → Bool} {score : Nat}
    (faces : A.Faces roots bits score) :
    2 * total roots A.ports + total roots (A.available bits) ≤ 2 * score := by
  have id : total roots (fun r =>
      2 * A.ports r + A.available bits r + doublePort (A.paired r) (A.ports r) +
      3 * (pairedFull (A.paired r) (A.after bits r) (faces.left r) +
           pairedFull (A.paired r) (A.after bits r) (faces.right r))) =
      total roots (fun r =>
      twiceCost (A.paired r) (A.after bits r) (faces.left r) +
      twiceCost (A.paired r) (A.after bits r) (faces.right r) +
      5 * defect (A.paired r) (A.ports r) (faces.left r)) := by
    apply total_congr
    intro r _
    exact port_identity _ _ _ _ _ (A.positive bits r) (A.room bits r) (faces.complementary r)
  simp only [total_add, total_mul] at id
  have hl := faces.leftCost
  have hr := faces.rightCost
  have hb := faces.bad
  omega

/-- The cover and the face comparison for one configuration. In the
cover inequality each page in the maximal family costs three edges.
The graph argument must supply this inequality and the two outcomes
for every subset. -/
structure CoverInputs (roots : List R) (score J base target : Nat) : Prop where
  distinct : roots.Nodup
  allRoots : ∀ r, r ∈ roots
  portCount : total roots A.ports = 4 * J
  faces : ∀ bits, Nonempty (A.Faces roots bits score)
  covers : target ≤ base + total roots A.firstPrice + 3 * A.pages.length

/-- The nonnegative variables used in TuzaUniform.fromSwitches, plus
the residual slack. Take target = t + p and base = 3(a+m) + 2J + u. -/
theorem cover_slack {roots : List R} {score J base target : Nat}
    (h : A.CoverInputs roots score J base target) :
    ∃ cTwice N : Nat, cTwice + 4 * J = score ∧ N + target = base + 2 * cTwice ∧
      A.pages.length + 9 * total roots A.fullZero ≤ 3 * N := by
  obtain ⟨bits, hp⟩ := A.choose_paid roots h.distinct h.allRoots
  obtain ⟨faces⟩ := h.faces bits
  have he := A.excess_bound faces
  rw [h.portCount] at he
  have hc := h.covers
  exact ⟨score - 4 * J, base + 2 * (score - 4 * J) - target, by omega⟩

end Replacements
end TuzaUniform.Switch
