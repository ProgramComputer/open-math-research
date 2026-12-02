import AngularPlacementGeometry
import WitnessLedger

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real WitnessLedger

/-- Read the actual dyadic endpoints and rank from the same gap structure as
the original-row sign checker. -/
def angularGapCheck (g : Gap) (w : AngularFence × AngularFence) : Bool :=
  let l := w.1
  let r := w.2
  l.OK && r.OK && decide (0 < g.n ∧ l.a*g.n = g.rank*l.b ∧ r.a*g.n = (g.rank+1)*r.b ∧
    l.u*2^g.a.bits ≤ g.a.num*2^l.e ∧ g.b.num*2^r.d ≤ r.l*2^g.b.bits ∧
    g.a.num*2^g.b.bits < g.b.num*2^g.a.bits)

def angularGapTable : List Gap → List (AngularFence × AngularFence) → Bool
  | [], [] => true
  | g::gs, w::ws => angularGapCheck g w && angularGapTable gs ws
  | _, _ => false

def originalGapPlacement (g : Gap) : Prop :=
  exp (-angleCoordinate (integerPhaseAngle g.n g.rank)) < (g.a.value:ℝ) ∧
  (g.a.value:ℝ) < g.b.value ∧
  (g.b.value:ℝ) < exp (-angleCoordinate (integerPhaseAngle g.n (g.rank+1)))

theorem originalGapPlacement_of_check {g : Gap} {w : AngularFence × AngularFence}
    (checked : angularGapCheck g w = true) : originalGapPlacement g := by
  simp only [angularGapCheck,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨hl,hr⟩,hn,ae,be,al,br,ab⟩ := checked
  have h := original_phase_bracket_of_fences hn w.1 w.2 hl hr ae be al br
  have hab : WitnessLedger.dyadicLT g.a g.b = true := decide_eq_true ab
  have lt := WitnessLedger.dyadicLT_sound hab
  refine ⟨?_,by exact_mod_cast lt,?_⟩
  · simpa only [WitnessLedger.Dyadic.value,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] using h.1
  · simpa only [WitnessLedger.Dyadic.value,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] using h.2

theorem originalGapPlacement_of_table {gs : List Gap} {ws : List (AngularFence × AngularFence)}
    (checked : angularGapTable gs ws = true) {g : Gap} (mem : g ∈ gs) : originalGapPlacement g := by
  induction gs generalizing ws with
  | nil => simp at mem
  | cons x xs ih =>
    cases ws with
    | nil => simp [angularGapTable] at checked
    | cons w rest =>
      obtain ⟨hx,ht⟩ := Bool.and_eq_true_iff.mp checked
      rcases List.mem_cons.mp mem with h | h
      · subst g; exact originalGapPlacement_of_check hx
      · exact ih ht h

#print axioms originalGapPlacement_of_table
end OpenMathResearch.LongCycleExcedances
