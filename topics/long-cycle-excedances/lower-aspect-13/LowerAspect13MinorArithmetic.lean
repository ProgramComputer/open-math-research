import IntermediateMinorArithmetic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

set_option autoImplicit false
namespace OpenMathResearch.IntermediateMinorPoles
open Finset
namespace Box

/-- The gamma density uses a lower square root rounded to a quarter. -/
def lowerMesh (b : Box) : ℚ :=
  1/(b.lo:ℚ)+2/(5*((Nat.sqrt (16*(b.kLo-1)):ℚ)/4))

def lowerDensity (b : Box) : ℚ :=
  if 0 < b.decay then min b.lowerMesh (1/taylor b.decay) else b.lowerMesh

def lowerChord (b : Box) (p : ℕ) : ℚ :=
  upperPi*((p:ℚ)-1)*b.lowerDensity*(1+b.verticalSq p)^(b.kHi/2)

def lowerLogRatio (b : Box) (p : ℕ) : ℚ :=
  b.lowerChord p-b.geometricAt p 251 13

def lowerTaylor (z : ℚ) : ℚ :=
  ∑ j ∈ range 16, z^(j+1)/((j+1).factorial:ℚ)

def possiblyEnclosed (b : Box) (i : ℕ) : Prop :=
  ((3+2*i:ℕ):ℚ)^2-1 ≤ b.support

instance (b : Box) (i : ℕ) : Decidable (b.possiblyEnclosed i) := by
  unfold possiblyEnclosed
  infer_instance

def minorCap (b : Box) (i : ℕ) : ℚ :=
  if b.possiblyEnclosed i then 1/(1+lowerTaylor (-b.lowerLogRatio (3+2*i))) else 0

def sumMinorCaps (b : Box) : ℚ := ∑ i ∈ range 5, b.minorCap i
def sumWeightedMinorCaps (b : Box) : ℚ :=
  ∑ i ∈ range 5, ((3+2*i:ℕ):ℚ)*b.minorCap i

def lowerChecks (b : Box) : Bool :=
  (List.range 5).all (fun i => decide (b.possiblyEnclosed i → b.lowerLogRatio (3+2*i) < 0)) &&
  decide (1/5+b.sumMinorCaps ≤ 1/2 ∧
    (1/5+b.sumMinorCaps)^2+(2/5+b.sumWeightedMinorCaps)^2 < (1:ℚ))

theorem lower_neg_of_check {b : Box} (h : b.lowerChecks = true) {i : ℕ} (hi : i < 5)
    (hp : b.possiblyEnclosed i) : b.lowerLogRatio (3+2*i) < 0 := by
  simp only [lowerChecks,Bool.and_eq_true] at h
  exact (of_decide_eq_true (List.all_eq_true.mp h.1 i (List.mem_range.mpr hi))) hp

theorem lower_joint_of_check {b : Box} (h : b.lowerChecks = true) :
    (1/5:ℝ)+(b.sumMinorCaps:ℝ) ≤ 1/2 ∧
    ((1/5:ℝ)+(b.sumMinorCaps:ℝ))^2+((2/5:ℝ)+(b.sumWeightedMinorCaps:ℝ))^2 < 1 := by
  simp only [lowerChecks,Bool.and_eq_true,decide_eq_true_eq] at h
  constructor
  · have e := (Rat.cast_le (K:=ℝ)).mpr h.2.1
    push_cast at e
    exact e
  · have e := (Rat.cast_lt (K:=ℝ)).mpr h.2.2
    push_cast at e
    exact e

end Box
#print axioms Box.lower_neg_of_check
#print axioms Box.lower_joint_of_check
end OpenMathResearch.IntermediateMinorPoles
