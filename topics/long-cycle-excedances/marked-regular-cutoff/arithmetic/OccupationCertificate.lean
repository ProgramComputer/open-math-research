import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

set_option autoImplicit false

namespace OpenMathResearch.LongCycleExcedances.OccupationCertificate
open Finset

def scale : ℕ := 10^10

def firstOmitted : ℕ := 33

def ticks (q : ℚ) : ℕ := (⌈(scale:ℚ)*q⌉ : ℤ).toNat

def tickValue (n : ℕ) : ℚ := (n:ℚ)/scale

theorem le_tickValue (q : ℚ) : q ≤ tickValue (ticks q) := by
  have ht : (⌈(scale:ℚ)*q⌉ : ℤ) ≤ (ticks q : ℤ) := by
    unfold ticks
    omega
  have hq : (scale:ℚ)*q ≤ (ticks q : ℚ) :=
    (Int.le_ceil _).trans (by exact_mod_cast ht)
  have hp : (0:ℚ) < scale := by norm_num [scale]
  exact (le_div_iff₀ hp).mpr (by rwa [mul_comm])

structure Slab where
  lower : ℚ
  upper : ℚ
  minCutoff : ℕ
  maxCutoff : ℕ
  minAngle : ℕ
  angle : ℚ
  deriving Repr

def Slab.exponent (s : Slab) : ℕ := min 16 ((s.minCutoff-1)/2)

def Slab.load (s : Slab) : ℚ :=
  if s.minAngle = 0 then 6/5 else max (6/5) (s.lower*(s.minAngle:ℚ)^2/s.maxCutoff)

def Slab.firstLength (s : Slab) : ℚ := 1-1/(s.minCutoff:ℚ)

def Slab.last (s : Slab) : ℕ := (⌊5*(s.upper-1+1/(s.minCutoff:ℚ))⌋ : ℤ).toNat

def Slab.lastMarked (s : Slab) : ℕ := (⌊5*(s.upper-2+1/(s.minCutoff:ℚ))⌋ : ℤ).toNat

def Slab.baseline (s : Slab) : ℚ := if s.lower < 3 then 1 else 547/500

def Slab.angleValid (s : Slab) : Prop :=
  0 < s.angle ∧ (s.angle ≤ s.minAngle ∨ s.angle^2*s.upper ≤ s.load*s.minCutoff)

instance (s : Slab) : Decidable s.angleValid := by
  unfold Slab.angleValid
  infer_instance

def rawKernel (s : Slab) (p : ℤ) (length : ℚ) : ℚ :=
  ((1+((p:ℚ)^2-1)*s.load*length/(2*(s.exponent:ℚ)*s.upper))^s.exponent)⁻¹

def radialKernel (s : Slab) (p : ℤ) (length : ℚ) : ℚ :=
  tickValue (ticks (rawKernel s p length))

theorem radial_le_kernel (s : Slab) (p : ℤ) (length : ℚ) :
    rawKernel s p length ≤ radialKernel s p length := le_tickValue _

def retained : List ℤ :=
  (List.range (firstOmitted-1)).map fun j => 2*(j:ℤ)+2-firstOmitted

def centers : List ℕ := (List.range ((firstOmitted-1)/2)).map fun j => 2*j+1

def tail (s : Slab) : ℚ :=
  2*(firstOmitted:ℚ)^3*radialKernel s firstOmitted s.firstLength

def uniformGap (s : Slab) : ℚ :=
  ((retained.map (radialKernel s · s.firstLength)).sum+tail s)/2

def gap (s : Slab) (a : ℕ) (length : ℚ) : ℚ :=
  tail s/2 + (retained.map fun p =>
    if p = (a:ℤ) then 0 else radialKernel s p length / ((p-(a:ℤ)).natAbs:ℚ)).sum

def totalMass (s : Slab) : ℚ := (11/4)*uniformGap s/s.angle

def uniformProduct (s : Slab) : ℚ := ((1-totalMass s/16)^16)⁻¹

def degreeMass (K b : ℕ) : ℚ :=
  if b = 4 then 1
  else if b ≤ 8 then 1/(((b-1:ℕ):ℚ)/4-1/(K:ℚ))-4/(b:ℚ)+
    (if b = 8 then 1/(4*(K:ℚ)) else 0)
  else (1/4+1/(K:ℚ))/(2*((((b-1)/4).factorial:ℕ):ℚ))

def linearWeight (s : Slab) (a b : ℕ) : ℚ :=
  if b < 4 then 0
  else degreeMass s.minCutoff b*gap s a (max 1 (((b-1:ℕ):ℚ)/4)-1/(s.minCutoff:ℚ))/s.angle

def linearCheck (s : Slab) (a : ℕ) (linear : Array ℕ) : Bool :=
  (List.range (s.last+1)).all fun b => decide (linearWeight s a b ≤ tickValue linear[b]!)

def recurrenceSum (linear q : Array ℕ) (m : ℕ) : ℕ :=
  ∑ ij ∈ antidiagonal m, (ij.1+1)*linear[ij.1+1]!*q[ij.2]!

def recurrenceCheck (s : Slab) (linear q : Array ℕ) : Bool :=
  decide (q[0]! = scale) &&
    (List.range s.last).all fun m => decide (recurrenceSum linear q m ≤ (m+1)*q[m+1]!*scale)

theorem linear_le_units {s : Slab} {a : ℕ} {linear : Array ℕ}
    (h : linearCheck s a linear = true) {b : ℕ} (hb : b ≤ s.last) :
    linearWeight s a b ≤ tickValue linear[b]! := by
  have hb' : b ∈ List.range (s.last+1) := List.mem_range.mpr (by omega)
  exact of_decide_eq_true ((List.all_eq_true.mp h) b hb')

theorem recurrence_zero {s : Slab} {linear q : Array ℕ}
    (h : recurrenceCheck s linear q = true) : q[0]! = scale := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem recurrence_le_units {s : Slab} {linear q : Array ℕ}
    (h : recurrenceCheck s linear q = true) {m : ℕ} (hm : m < s.last) :
    (∑ ij ∈ antidiagonal m, (ij.1+1)*linear[ij.1+1]!*q[ij.2]!) ≤ (m+1)*q[m+1]!*scale := by
  have hm' : m ∈ List.range s.last := List.mem_range.mpr hm
  exact of_decide_eq_true ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2) m hm')

def regularWeight (length : ℚ) : ℚ :=
  if 2 ≤ length then 1/(2*((((⌊length⌋ : ℤ).toNat).factorial:ℕ):ℚ)) else 1/length

def probability (K : ℕ) : ℚ :=
  if 100 ≤ K then 4/7 else if 22 ≤ K then 59/100 else 61/100

def atomWeight (s : Slab) (g : ℚ) (h : ℕ) : ℚ :=
  s.upper/s.load*g*(g/s.angle)^(h-1)/(h.factorial:ℚ)

def atomCost (s : Slab) (g : ℚ) : ℚ :=
  let lo := (⌊s.lower⌋ : ℤ).toNat
  let hi := (⌊s.upper⌋ : ℤ).toNat
  (List.range (hi+1-lo)).foldl (fun acc j => max acc (atomWeight s g (lo+j))) 0

structure Costs (α : Type) where
  principal : α
  farValue : α
  regularJump : α
  markedCutoff : α
  cutoffAtoms : α
  deriving Repr

def Costs.add (a b : Costs ℚ) : Costs ℚ :=
  ⟨a.principal+b.principal, a.farValue+b.farValue, a.regularJump+b.regularJump,
    a.markedCutoff+b.markedCutoff, a.cutoffAtoms+b.cutoffAtoms⟩

def Costs.total (c : Costs ℕ) : ℕ :=
  c.principal+c.farValue+c.regularJump+c.markedCutoff+c.cutoffAtoms

def Costs.leTicks (a : Costs ℚ) (b : Costs ℕ) : Prop :=
  a.principal ≤ tickValue b.principal ∧ a.farValue ≤ tickValue b.farValue ∧
  a.regularJump ≤ tickValue b.regularJump ∧ a.markedCutoff ≤ tickValue b.markedCutoff ∧
  a.cutoffAtoms ≤ tickValue b.cutoffAtoms

instance (a : Costs ℚ) (b : Costs ℕ) : Decidable (a.leTicks b) := by
  unfold Costs.leTicks
  infer_instance

def binCosts (s : Slab) (a b : ℕ) (q : Array ℕ) : Costs ℚ :=
  let mass := tickValue (2*q[b]!)
  let residual := max 1 (s.lower-(b:ℚ)/4)
  let prob := max (probability s.minCutoff) (1/residual)
  let radial := radialKernel s a (if b=0 then s.upper else residual)
  let forced := max 1 (s.lower-1-(b:ℚ)/4)
  ⟨if a=1 ∧ b≠0 then mass*prob else 0,
    if 1<a then mass*a*radial*prob else 0,
    mass*regularWeight residual*radial/s.angle,
    if b≤s.lastMarked then mass*radialKernel s a 1*regularWeight forced*
      gap s a (forced-1/(s.minCutoff:ℚ))/s.angle^2 else 0,
    0⟩

def headCosts (s : Slab) (a : ℕ) (q : Array ℕ) : Costs ℚ :=
  (List.range (s.last+1)).foldl (fun acc b => acc.add (binCosts s a b q))
    ⟨0,0,0,0,2*radialKernel s a 1*atomCost s (gap s a s.firstLength)⟩

def tailCosts (s : Slab) : Costs ℚ :=
  let v := tail s*uniformProduct s
  ⟨0,v,v/s.angle,v*uniformGap s/s.angle^2,tail s*atomCost s (uniformGap s)⟩

def costs (s : Slab) (q : Array (Array ℕ)) : Costs ℚ :=
  centers.foldl (fun acc a => acc.add (headCosts s a q[a/2]!)) (tailCosts s)

def Slab.geometry (s : Slab) : Prop :=
  2 < s.lower ∧ s.lower ≤ s.upper ∧ 13 ≤ s.minCutoff ∧
  0 < s.exponent ∧ 2*s.exponent+1 ≤ s.minCutoff ∧ s.angleValid ∧
  (6/5 : ℚ) ≤ s.load ∧
  (2*(s.exponent:ℚ)*s.upper ≤ ((firstOmitted:ℚ)^2+1)*s.load*s.firstLength) ∧
  0 ≤ totalMass s ∧ totalMass s < 16

instance (s : Slab) : Decidable s.geometry := by
  unfold Slab.geometry
  infer_instance

structure SlabCertificate (s : Slab) where
  linear : Array (Array ℕ)
  q : Array (Array ℕ)
  caps : Costs ℕ
  margin : ℕ
  marginPositive : 0 < margin
  geometry : s.geometry
  linearValid : ∀ a ∈ centers, linearCheck s a linear[a/2]! = true
  recurrenceValid : ∀ a ∈ centers, recurrenceCheck s linear[a/2]! q[a/2]! = true
  costs_le : (costs s q).leTicks caps
  margin_le : (margin:ℚ)/10^6 ≤ s.baseline-tickValue caps.total

def linearTableCheck (s : Slab) (linear : Array (Array ℕ)) : Bool :=
  centers.all fun a => linearCheck s a linear[a/2]!

def recurrenceTableCheck (s : Slab) (linear q : Array (Array ℕ)) : Bool :=
  centers.all fun a => recurrenceCheck s linear[a/2]! q[a/2]!

def certificateOfChecks (s : Slab) (linear q : Array (Array ℕ)) (caps : Costs ℕ) (margin : ℕ)
    (hpositive : 0 < margin) (geom : s.geometry) (hlinear : linearTableCheck s linear = true)
    (hrec : recurrenceTableCheck s linear q = true) (hcost : (costs s q).leTicks caps)
    (hmargin : (margin:ℚ)/10^6 ≤ s.baseline-tickValue caps.total) : SlabCertificate s :=
  ⟨linear,q,caps,margin,hpositive,geom,List.all_eq_true.mp hlinear,List.all_eq_true.mp hrec,hcost,hmargin⟩

theorem SlabCertificate.numeric_margin {s : Slab} (c : SlabCertificate s) :
    (c.margin:ℚ)/10^6 ≤ s.baseline-
      ((costs s c.q).principal+(costs s c.q).farValue+(costs s c.q).regularJump+
        (costs s c.q).markedCutoff+(costs s c.q).cutoffAtoms) := by
  obtain ⟨hp,hf,hr,hm,ha⟩ := c.costs_le
  have ht := c.margin_le
  unfold Costs.total tickValue at *
  push_cast at ht
  rw [add_div,add_div,add_div,add_div] at ht
  linarith only [ht,hp,hf,hr,hm,ha]

theorem SlabCertificate.numeric_positive {s : Slab} (c : SlabCertificate s) :
    (costs s c.q).principal+(costs s c.q).farValue+(costs s c.q).regularJump+
      (costs s c.q).markedCutoff+(costs s c.q).cutoffAtoms < s.baseline := by
  have hpos : 0 < (c.margin:ℚ)/10^6 := by
    have := c.marginPositive
    positivity
  linarith only [hpos,c.numeric_margin]

#print axioms radial_le_kernel
#print axioms recurrence_le_units
#print axioms SlabCertificate.numeric_positive
end OpenMathResearch.LongCycleExcedances.OccupationCertificate
