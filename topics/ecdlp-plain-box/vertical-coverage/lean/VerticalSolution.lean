import VerticalEnergy
import VerticalTarget
import VerticalVariance

open Finset
namespace Vertical
variable {p : ℕ} [Fact p.Prime]

theorem local_charge (A b : ZMod p) (S : Finset (ZMod p)) (h : 24 ≤ S.card)
    (T : ℕ) (ht : (Prescribed.targets A b S).card ≤ T) :
    S.card^4 ≤ (if 4 * (live A S b).card < S.card then S.card^4 else 0) +
      1024*T*energy A b S := by
  split
  · omega
  next hd =>
    have hq : 6 ≤ (live A S b).card := by omega
    have hp := pair_bound A (live A S b)
    have hc : S.card^2 ≤ 32 * (chordPair A b S).card := by
      unfold chordPair
      have hh := Nat.pow_le_pow_left (le_of_not_gt hd) 2
      nlinarith [Nat.mul_le_mul_left (live A S b).card hq]
    have hi : imageX A b S ⊆ (Prescribed.targets A b S).image Prod.fst :=
      image_subset_iff.mpr fun _ hx => actual_target hx
    have hsize := (card_le_card hi).trans (card_image_le.trans ht)
    calc
      _ = (S.card^2)^2 := by ring
      _ ≤ (32 * (chordPair A b S).card)^2 := Nat.pow_le_pow_left hc 2
      _ = 1024 * (chordPair A b S).card^2 := by ring
      _ ≤ 1024 * ((imageX A b S).card * energy A b S) :=
        Nat.mul_le_mul_left _ (image_bound A b S)
      _ ≤ _ := by rw [zero_add, mul_assoc]; gcongr

theorem coverage : Prescribed.Statement := by
  intro p inst hp A S hs hsize T
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ¬ ((2 : ℕ) : ZMod p) = 0
    rw [ZMod.natCast_eq_zero_iff]
    exact fun h => (not_lt_of_ge (Nat.le_of_dvd (by decide) h)) (by omega)
  let bad := univ.filter fun b : ZMod p => (Prescribed.targets A b S).card ≤ T
  let thin := univ.filter fun b : ZMod p => 4 * (live A S b).card < S.card
  have hthin : S.card * thin.card ≤ 12*p := sparse_bound hp A S
  have total := energy_total h2 A S hsize
  have hsum : bad.card * S.card^4 ≤ thin.card * S.card^4 +
      1024*T*(∑ b : ZMod p, energy A b S) := by
    calc
      _ = ∑ _b ∈ bad, S.card^4 := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ b ∈ bad, ((if 4 * (live A S b).card < S.card then S.card^4 else 0) +
          1024*T*energy A b S) :=
        sum_le_sum fun b hb => local_charge A b S hs T (mem_filter.mp hb).2
      _ ≤ ∑ b : ZMod p, ((if 4 * (live A S b).card < S.card then S.card^4 else 0) +
          1024*T*energy A b S) := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, smul_eq_mul]
  change S.card^2 * bad.card ≤ _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < S.card^2 by positivity)
  calc
    _ = bad.card * S.card^4 := by ring
    _ ≤ _ := hsum
    _ = S.card^3 * (S.card*thin.card) + 1024*T*(∑ b : ZMod p, energy A b S) := by ring
    _ ≤ S.card^3 * (12*p) + 1024*T*(5*p*S.card^2) := by gcongr
    _ = _ := by ring

#print axioms coverage
end Vertical
