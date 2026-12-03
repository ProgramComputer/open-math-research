import IntermediateMinorArithmetic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

set_option autoImplicit false
namespace OpenMathResearch.IntermediateMinorPoles.Box
open Finset

/-- The gamma density uses a lower square root rounded to a quarter. -/
def lowerMesh (b : Box) : ℚ :=
  1/(b.lo:ℚ)+2/(5*((Nat.sqrt (16*(b.kLo-1)):ℚ)/4))

def lowerDensity (b : Box) : ℚ :=
  if 0 < b.decay then min b.lowerMesh (1/taylor b.decay) else b.lowerMesh

def lowerChord (b : Box) (p : ℕ) : ℚ :=
  upperPi*((p:ℚ)-1)*b.lowerDensity*(1+b.verticalSq p)^(b.kHi/2)

def logRatioAt (b : Box) (p sizeFloor aspect : ℕ) : ℚ :=
  b.lowerChord p-b.geometricAt p sizeFloor aspect

def lowerTaylor (z : ℚ) : ℚ :=
  ∑ j ∈ range 16, z^(j+1)/((j+1).factorial:ℚ)

def possiblyEnclosed (b : Box) (i : ℕ) : Prop :=
  ((3+2*i:ℕ):ℚ)^2-1 ≤ b.support

instance (b : Box) (i : ℕ) : Decidable (b.possiblyEnclosed i) := by
  unfold possiblyEnclosed
  infer_instance

def minorCapAt (b : Box) (i sizeFloor aspect : ℕ) : ℚ :=
  if b.possiblyEnclosed i then 1/(1+lowerTaylor (-b.logRatioAt (3+2*i) sizeFloor aspect)) else 0

def sumMinorCapsAt (b : Box) (sizeFloor aspect labels : ℕ) : ℚ :=
  ∑ i ∈ range labels, b.minorCapAt i sizeFloor aspect
def sumWeightedMinorCapsAt (b : Box) (sizeFloor aspect labels : ℕ) : ℚ :=
  ∑ i ∈ range labels, ((3+2*i:ℕ):ℚ)*b.minorCapAt i sizeFloor aspect

def checksAt (sizeFloor aspect labels : ℕ) (b : Box) : Bool :=
  (List.range labels).all (fun i => decide (b.possiblyEnclosed i → b.logRatioAt (3+2*i) sizeFloor aspect < 0)) &&
  decide (1/5+b.sumMinorCapsAt sizeFloor aspect labels ≤ 1/2 ∧
    (1/5+b.sumMinorCapsAt sizeFloor aspect labels)^2+(2/5+b.sumWeightedMinorCapsAt sizeFloor aspect labels)^2 < (1:ℚ))

theorem neg_of_checkAt {sizeFloor aspect labels : ℕ}
    {b : Box} (h : checksAt sizeFloor aspect labels b = true) {i : ℕ} (hi : i < labels)
    (hp : b.possiblyEnclosed i) : b.logRatioAt (3+2*i) sizeFloor aspect < 0 := by
  simp only [checksAt,Bool.and_eq_true] at h
  exact (of_decide_eq_true (List.all_eq_true.mp h.1 i (List.mem_range.mpr hi))) hp

theorem joint_of_checkAt {sizeFloor aspect labels : ℕ}
    {b : Box} (h : checksAt sizeFloor aspect labels b = true) :
    (1/5:ℝ)+(b.sumMinorCapsAt sizeFloor aspect labels:ℝ) ≤ 1/2 ∧
    ((1/5:ℝ)+(b.sumMinorCapsAt sizeFloor aspect labels:ℝ))^2+((2/5:ℝ)+(b.sumWeightedMinorCapsAt sizeFloor aspect labels:ℝ))^2 < 1 := by
  simp only [checksAt,Bool.and_eq_true,decide_eq_true_eq] at h
  constructor
  · have e := (Rat.cast_le (K:=ℝ)).mpr h.2.1
    push_cast at e
    exact e
  · have e := (Rat.cast_lt (K:=ℝ)).mpr h.2.2
    push_cast at e
    exact e

abbrev lowerLogRatio (b : Box) (p : ℕ) := b.logRatioAt p 251 13
abbrev minorCap (b : Box) (i : ℕ) := b.minorCapAt i 251 13
abbrev sumMinorCaps (b : Box) := b.sumMinorCapsAt 251 13 5
abbrev sumWeightedMinorCaps (b : Box) := b.sumWeightedMinorCapsAt 251 13 5
abbrev lowerChecks := checksAt 251 13 5

theorem lower_neg_of_check {b : Box} (h : b.lowerChecks = true) {i : ℕ} (hi : i < 5)
    (hp : b.possiblyEnclosed i) : b.lowerLogRatio (3+2*i) < 0 := neg_of_checkAt h hi hp

theorem lower_joint_of_check {b : Box} (h : b.lowerChecks = true) :
    (1/5:ℝ)+(b.sumMinorCaps:ℝ) ≤ 1/2 ∧
    ((1/5:ℝ)+(b.sumMinorCaps:ℝ))^2+((2/5:ℝ)+(b.sumWeightedMinorCaps:ℝ))^2 < 1 :=
  joint_of_checkAt h

#print axioms neg_of_checkAt
#print axioms joint_of_checkAt
#print axioms lower_neg_of_check
#print axioms lower_joint_of_check
end OpenMathResearch.IntermediateMinorPoles.Box
