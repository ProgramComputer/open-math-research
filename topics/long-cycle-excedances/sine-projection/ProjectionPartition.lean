import OriginalDeterminantPhaseWindow

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real OpenMathResearch.LongCycleExcedances

/-- Closed cutoff, old-size and twice-height intervals for the physical cells. -/
structure ProjectionBox where
  first : ℕ
  last : ℕ
  kLo : ℕ
  kHi : ℕ
  s2Lo : ℕ
  s2Hi : ℕ

namespace ProjectionBox

def Contains (b : ProjectionBox) (n k : ℕ) (s : ℝ) : Prop :=
  b.first ≤ n ∧ n ≤ b.last ∧ b.kLo ≤ k ∧ k ≤ b.kHi ∧
    (b.s2Lo:ℝ)/2 ≤ s ∧ s ≤ (b.s2Hi:ℝ)/2

/-- A positive determinant witness at every required angle in this box. -/
def Sound (b : ProjectionBox) (aspect : ℕ) : Prop :=
  ∀ {n k : ℕ} {θ : ℝ}, aspect*k ≤ n → n < (aspect+1)*k →
    0 < θ → θ ≤ π/2 → integerPhaseAngle n (uniformJoinRank n+1) ≤ θ →
    (6/5:ℝ) ≤ (n:ℝ)*sin θ^2 → b.Contains n k ((π/sin θ)*cos θ) →
    0 < scaledOriginalDeterminant k n θ

/-- Restrict the size interval using the cutoff interval and the half-open aspect. -/
def tighten (b : ProjectionBox) (aspect : ℕ) : ProjectionBox :=
  { b with first := max b.first (aspect*b.kLo), last := min b.last ((aspect+1)*b.kHi-1) }

theorem sound_of_tighten {b : ProjectionBox} {aspect : ℕ}
    (h : (b.tighten aspect).Sound aspect) : b.Sound aspect := by
  intro n k θ hlo hhi hp hθ hf hload hb
  obtain ⟨hfirst,hlast,hkLo,hkHi,hsLo,hsHi⟩ := hb
  have hL := (Nat.mul_le_mul_left aspect hkLo).trans hlo
  have hU := hhi.trans_le (Nat.mul_le_mul_left (aspect+1) hkHi)
  exact h hlo hhi hp hθ hf hload
    ⟨max_le hfirst hL,le_min hlast (by omega),hkLo,hkHi,hsLo,hsHi⟩

theorem sound_split_cutoff {b : ProjectionBox} {aspect m : ℕ}
    (left : {b with kHi := m}.Sound aspect)
    (right : {b with kLo := m+1}.Sound aspect) : b.Sound aspect := by
  intro n k θ hlo hhi hp hθ hf hload hb
  obtain ⟨hfirst,hlast,hkLo,hkHi,hsLo,hsHi⟩ := hb
  by_cases hm : k ≤ m
  · exact left hlo hhi hp hθ hf hload ⟨hfirst,hlast,hkLo,hm,hsLo,hsHi⟩
  · exact right hlo hhi hp hθ hf hload ⟨hfirst,hlast,show m+1 ≤ k by omega,hkHi,hsLo,hsHi⟩

theorem sound_split_height {b : ProjectionBox} {aspect m : ℕ}
    (left : {b with s2Hi := m}.Sound aspect)
    (right : {b with s2Lo := m}.Sound aspect) : b.Sound aspect := by
  intro n k θ hlo hhi hp hθ hf hload hb
  obtain ⟨hfirst,hlast,hkLo,hkHi,hsLo,hsHi⟩ := hb
  by_cases hm : (π/sin θ)*cos θ ≤ (m:ℝ)/2
  · exact left hlo hhi hp hθ hf hload ⟨hfirst,hlast,hkLo,hkHi,hsLo,hm⟩
  · exact right hlo hhi hp hθ hf hload ⟨hfirst,hlast,hkLo,hkHi,le_of_not_ge hm,hsHi⟩

theorem sound_split_size {b : ProjectionBox} {aspect m : ℕ}
    (left : {b with last := m}.Sound aspect)
    (right : {b with first := m+1}.Sound aspect) : b.Sound aspect := by
  intro n k θ hlo hhi hp hθ hf hload hb
  obtain ⟨hfirst,hlast,hkLo,hkHi,hsLo,hsHi⟩ := hb
  by_cases hm : n ≤ m
  · exact left hlo hhi hp hθ hf hload ⟨hfirst,hm,hkLo,hkHi,hsLo,hsHi⟩
  · exact right hlo hhi hp hθ hf hload ⟨show m+1 ≤ n by omega,hlast,hkLo,hkHi,hsLo,hsHi⟩

theorem sound_empty_size {b : ProjectionBox} {aspect : ℕ} (h : b.last < b.first) :
    b.Sound aspect := by
  intro n k θ _ _ _ _ _ _ hb
  exact (not_le_of_gt (h.trans_le hb.1) hb.2.1).elim

#print axioms sound_of_tighten
#print axioms sound_split_cutoff
#print axioms sound_split_height
#print axioms sound_split_size
#print axioms sound_empty_size
end ProjectionBox
end RepositoryQuotientAudit
