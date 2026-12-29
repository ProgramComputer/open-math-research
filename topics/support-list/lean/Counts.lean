import Split
import Mathlib.Tactic.NormNum

open Finset
namespace Alloc

theorem mass (s : ℕ) (t : Finset ℕ) :
    ∑ i ∈ t, equal s i = ((t ∩ range s).card : ℝ) / s := by
  unfold equal
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
  have h : t.filter (fun i => i < s) = t ∩ range s := by ext; simp
  rw [h]

theorem win_iff {s : ℕ} (hp : 1 ≤ s) (t : Finset ℕ) :
    d < ∑ i ∈ t, equal s i ↔ 11 * s < (t ∩ range s).card * 64 := by
  have h : (0:ℝ) < s := by exact_mod_cast (show 0 < s from hp)
  rw [mass, d, div_lt_div_iff₀ (by norm_num) h]
  norm_cast

def bin (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

theorem bin_eq (n k : ℕ) : bin n k = n.choose k := by
  unfold bin
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹_›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def term (s j : ℕ) :=
  if 11*s < j*64 then bin s j * bin (37-s) (6-j) else 0

def total (s : ℕ) : ℕ :=
  0 + term s 0 + term s 1 + term s 2 + term s 3 + term s 4 + term s 5 + term s 6

theorem count {s : ℕ} (hpos : 1 ≤ s) (hs : s ≤ 37) :
    wins (equal s) = total s := by
  let g (t : Finset ℕ) := (t ∩ range s).card
  let f (t : Finset ℕ) : ℕ := if d < ∑ i ∈ t, equal s i then 1 else 0
  have hmap : ∀ t ∈ (range 37).powersetCard 6, g t ∈ range 7 := by
    intro t ht
    have hle : g t ≤ t.card := card_le_card inter_subset_left
    rw [mem_range]
    have := (mem_powersetCard.mp ht).2
    omega
  have hfirst : wins (equal s) = ∑ t ∈ (range 37).powersetCard 6, f t := by
    unfold wins f
    rw [← sum_filter]
    simp
  have hlast : total s = ∑ j ∈ range 7, term s j := by
    simp only [total, sum_range_succ, sum_range_zero]
  rw [hfirst, hlast, ← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ 6 := Nat.le_of_lt_succ (mem_range.mp hj)
  have hc := fiber (range s) (range_mono hs) j hj'
  rw [card_range] at hc
  have eq : ∀ t ∈ ((range 37).powersetCard 6).filter (fun t => g t = j),
      f t = if 11*s < j*64 then 1 else 0 := by
    intro t ht
    have hh : (t ∩ range s).card = j := (mem_filter.mp ht).2
    simp only [f, win_iff hpos, hh]
  rw [sum_congr rfl eq, sum_const, smul_eq_mul, term]
  split <;> simp [g, hc, bin_eq]

end Alloc
