import Squares
namespace Rainbow
open Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-- The twelve clauses for one twisted pair of squares, on eight
membership bits. The kernel checks the 256 possibilities. -/
theorem twisted : ∀ a b c d e f g h : Bool,
    (a ∨ b) → (b ∨ c) → (c ∨ d) → (a ∨ d) →
    (e ∨ f) → (f ∨ g) → (g ∨ h) → (e ∨ h) →
    (a ∨ e) → (b ∨ g) → (c ∨ f) → (d ∨ h) →
    5 ≤ a.toNat + b.toNat + c.toNat + d.toNat +
        e.toNat + f.toNat + g.toNat + h.toNat := by
  intro a b c d e f g h
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> decide +kernel

def bit (C : Finset ℕ) (i : ℕ) : Bool := decide (i ∈ C)

theorem testBit {C : Finset ℕ} (h : IsVertexCover vertices edges C)
    (i j k : ℕ) (he : (i,j,k) ∈ edges) : bit C i ∨ bit C j := by
  simpa only [bit, decide_eq_true_eq] using h.2 (i,j,k) he

theorem block0 {C : Finset ℕ} (hc : IsVertexCover vertices edges C) :
    5 ≤ (bit C 0).toNat + (bit C 1).toNat + (bit C 2).toNat + (bit C 3).toNat +
        (bit C 4).toNat + (bit C 5).toNat + (bit C 6).toNat + (bit C 7).toNat := by
  exact twisted (bit C 0) (bit C 1) (bit C 2) (bit C 3)
    (bit C 4) (bit C 5) (bit C 6) (bit C 7)
    (testBit hc 0 1 0 (by decide +kernel))
    (testBit hc 1 2 1 (by decide +kernel))
    (testBit hc 2 3 0 (by decide +kernel))
    (testBit hc 0 3 1 (by decide +kernel))
    (testBit hc 4 5 2 (by decide +kernel))
    (testBit hc 5 6 3 (by decide +kernel))
    (testBit hc 6 7 2 (by decide +kernel))
    (testBit hc 4 7 3 (by decide +kernel))
    (testBit hc 0 4 8 (by decide +kernel))
    (testBit hc 1 6 8 (by decide +kernel))
    (testBit hc 2 5 8 (by decide +kernel))
    (testBit hc 3 7 8 (by decide +kernel))

theorem block8 {C : Finset ℕ} (hc : IsVertexCover vertices edges C) :
    5 ≤ (bit C 8).toNat + (bit C 9).toNat + (bit C 10).toNat + (bit C 11).toNat +
        (bit C 12).toNat + (bit C 13).toNat + (bit C 14).toNat + (bit C 15).toNat := by
  exact twisted (bit C 8) (bit C 9) (bit C 10) (bit C 11)
    (bit C 12) (bit C 13) (bit C 14) (bit C 15)
    (testBit hc 8 9 4 (by decide +kernel))
    (testBit hc 9 10 5 (by decide +kernel))
    (testBit hc 10 11 4 (by decide +kernel))
    (testBit hc 8 11 5 (by decide +kernel))
    (testBit hc 12 13 6 (by decide +kernel))
    (testBit hc 13 14 7 (by decide +kernel))
    (testBit hc 14 15 6 (by decide +kernel))
    (testBit hc 12 15 7 (by decide +kernel))
    (testBit hc 8 12 8 (by decide +kernel))
    (testBit hc 9 14 8 (by decide +kernel))
    (testBit hc 10 13 8 (by decide +kernel))
    (testBit hc 11 15 8 (by decide +kernel))


theorem tally (C S : Finset ℕ) :
    (∑ i ∈ S, (bit C i).toNat) ≤ C.card := by
  have h : (∑ i ∈ S, (bit C i).toNat) = (S.filter (· ∈ C)).card := by
    calc
      _ = ∑ i ∈ S, if i ∈ C then 1 else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i ∈ C <;> simp [bit, hi]
      _ = _ := by rw [← sum_filter]; simp
  rw [h]
  exact card_le_card (fun _ ha => (mem_filter.mp ha).2)

theorem coverBound {C : Finset ℕ} (hc : IsVertexCover vertices edges C) :
    11 ≤ C.card := by
  have h₀ := block0 hc
  have h₈ := block8 hc
  have h₁ : 1 ≤ (bit C 16).toNat + (bit C 17).toNat := by
    rcases testBit hc 16 17 8 (by decide +kernel) with h | h <;>
      rw [h, Bool.toNat_true] <;> omega
  have h := tally C vertices
  simp [vertices] at h
  omega

theorem disproof : Disproof := by
  intro claim
  obtain ⟨C,M,hc,hm,le⟩ := claim vertices edges weight simple noTriangle proper feasible
  have := coverBound hc
  have := packingBound hm
  omega

#print axioms disproof
end Rainbow
