import CapClassificationStatement
import SixLaguerre

namespace FiniteLadderCap

open Polynomial

/-- A nonsplit row supplies a complex root with nonzero imaginary part. -/
theorem nonreal_of_nonsplit (s : ℕ)
    (h : ∃ n : ℕ, 1 ≤ n ∧ ¬ (Six.poly s n).Splits) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ z : ℂ,
      ((Six.poly s n).map Complex.ofRealHom).IsRoot z ∧ z.im ≠ 0 := by
  obtain ⟨n, hn, hs⟩ := h
  exact ⟨n, hn, Six.exists_nonreal_root _ hs⟩

/-- Combine the positive rows and the nonsplit witnesses without any
assumptions about the location of the complex zeros. -/
theorem claim_of_bounds
    (hpos : ∀ s : ℕ, 1 ≤ s → s ≤ 5 → AllRows s)
    (hneg : ∀ s : ℕ, 6 ≤ s → ∃ n : ℕ, 1 ≤ n ∧ ¬ (Six.poly s n).Splits) :
    Claim :=
  ⟨interlacing_iff_of_bounds hpos hneg, fun s hs => nonreal_of_nonsplit s (hneg s hs)⟩

#print axioms claim_of_bounds

end FiniteLadderCap
