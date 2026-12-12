import CapAggregateRow
import CapOriginalWindow
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section

namespace CapRationalEndpoint

/-- All widths in the strict short complement of the cap window. -/
private def shortWidths (s : ℕ) : Set ℕ := {i | 5*(i+1) < 2*s}

/-- All widths in the strict long complement of the cap window. -/
private def longWidths (s : ℕ) : Set ℕ := {i | s < 2*(i+1)}

private def windowWidths (s : ℕ) : Set ℕ := {i | i+1 ∈ capWindow s}

private def rowTerm (s i : ℕ) : ℝ := rowTail s i / 23^(i+1)

private theorem three_parts (s : ℕ) (f : ℕ → ℝ) :
    f = fun i =>
      (shortWidths s).indicator f i + (windowWidths s).indicator f i +
        (longWidths s).indicator f i := by
  funext i
  by_cases hs : 5*(i+1) < 2*s
  · have hnl : ¬ s < 2*(i+1) := by omega
    have hnw : i+1 ∉ capWindow s := fun h => hs.not_ge (mem_capWindow.mp h).1
    simp [shortWidths, windowWidths, longWidths, Set.indicator, hs, hnl, hnw]
  · by_cases hl : s < 2*(i+1)
    · have hnw : i+1 ∉ capWindow s := fun h => hl.not_ge (mem_capWindow.mp h).2
      simp [shortWidths, windowWidths, longWidths, Set.indicator, hs, hl, hnw]
    · have hw : i+1 ∈ capWindow s := mem_capWindow.mpr ⟨not_lt.mp hs, not_lt.mp hl⟩
      simp [shortWidths, windowWidths, longWidths, Set.indicator, hs, hl, hw]

private theorem tsum_window (s : ℕ) (hs : 0 < s) (f : ℕ → ℝ) :
    (∑' i, (windowWidths s).indicator f i) = ∑ n ∈ capWindow s, f (n-1) := by
  let W := (Finset.range (s/2)).filter fun i => i+1 ∈ capWindow s
  have hW (i : ℕ) : i ∈ W ↔ i+1 ∈ capWindow s := by
    simp only [W, Finset.mem_filter, Finset.mem_range]
    refine ⟨And.right, fun hi => ⟨?_, hi⟩⟩
    have hi' := (mem_capWindow.mp hi).2
    omega
  rw [tsum_eq_sum (s := W) (fun i hi => Set.indicator_of_notMem
    (show i ∉ windowWidths s from fun hw => hi ((hW i).mpr hw)) _)]
  apply Finset.sum_bij (fun i _ => i+1)
  · exact fun i hi => (hW i).mp hi
  · intro i _ j _ hij
    omega
  · intro n hn
    have hn0 : 0 < n := by
      have hleft := (mem_capWindow.mp hn).1
      omega
    refine ⟨n-1, (hW _).mpr ?_, by omega⟩
    simpa only [Nat.sub_add_cancel hn0] using hn
  · intro i hi
    rw [Set.indicator_of_mem (show i ∈ windowWidths s from (hW i).mp hi), Nat.add_sub_cancel]

private theorem indicator_abs_compare {f : ℕ → ℝ} (hf : Summable (fun i => |f i|)) (S : Set ℕ) :
    (∑' i, S.indicator f i) ≤ ∑' i, S.indicator (fun i => |f i|) i := by
  apply Summable.tsum_le_tsum _ (hf.of_abs.indicator S) (hf.indicator S)
  intro i
  by_cases hi : i ∈ S
  · simpa only [Set.indicator_of_mem hi] using le_abs_self (f i)
  · simp only [Set.indicator_of_notMem hi, le_rfl]

private theorem total_error_real {s : ℕ} (hs : 266 ≤ s) :
    400*(964/1000:ℝ)^s + (119/1000:ℝ)*(975/1000:ℝ)^s +
      (597/1000:ℝ)*(973/1000:ℝ)^s < 1/20 := by
  have h : ((400*(964/1000:ℚ)^s + (119/1000:ℚ)*(975/1000:ℚ)^s +
      (597/1000:ℚ)*(973/1000:ℚ)^s : ℚ) : ℝ) < ((1/20:ℚ) : ℝ) :=
    Rat.cast_lt.mpr (CapRates.totalError s hs)
  push_cast at h
  exact h

/-- The marked-series lower bound and the strict outside-window upper bounds
force a non-split original capped row in the exact large-cap window. -/
theorem nonSplit_of_tailBounds {s : ℕ} (hs : 266 ≤ s)
    (hsum : Summable (fun i => |rowTail s i| / (23:ℝ)^(i+1)))
    (hlower : (1/20:ℝ) ≤ (101/50:ℝ)^s *
      ∑' i, rowTail s i / (23:ℝ)^(i+1))
    (hshort : (101/50:ℝ)^s * ∑' i,
      (if 5*(i+1) < 2*s then |rowTail s i| / (23:ℝ)^(i+1) else 0)
        ≤ (119/1000:ℝ)*(975/1000:ℝ)^s)
    (hlong : (101/50:ℝ)^s * ∑' i,
      (if s < 2*(i+1) then |rowTail s i| / (23:ℝ)^(i+1) else 0)
        ≤ 400*(964/1000:ℝ)^s) :
    ∃ n ∈ capWindow s, ¬ (Six.poly s n).Splits := by
  by_contra hc
  have hreal (n : ℕ) (hn : n ∈ capWindow s) : (Six.poly s n).Splits := by
    by_contra h
    exact hc ⟨n, hn, h⟩
  let f := rowTerm s
  let b : ℝ := (101/50:ℝ)^s
  have hb : 0 ≤ b := by positivity
  have habs (i : ℕ) :
      |f i| = |rowTail s i| / (23:ℝ)^(i+1) := by
    unfold f rowTerm
    rw [abs_div, abs_of_nonneg (show 0 ≤ (23:ℝ)^(i+1) by positivity)]
  have ha : Summable (fun i => |f i|) := by simpa only [habs] using hsum
  have hf := ha.of_abs
  have hpart :
      (∑' i, f i) = (∑' i, (shortWidths s).indicator f i) +
        (∑' i, (windowWidths s).indicator f i) + (∑' i, (longWidths s).indicator f i) := by
    have he := congrArg (fun g : ℕ → ℝ => ∑' i, g i) (three_parts s f)
    rw [he,
      Summable.tsum_add ((hf.indicator _).add (hf.indicator _)) (hf.indicator _),
      Summable.tsum_add (hf.indicator _) (hf.indicator _)]
  have hS : b * (∑' i, (shortWidths s).indicator f i) ≤ (119/1000:ℝ)*(975/1000:ℝ)^s := by
    refine (mul_le_mul_of_nonneg_left (indicator_abs_compare ha _) hb).trans ?_
    simpa only [shortWidths, Set.indicator, Set.mem_ofPred_eq, habs] using hshort
  have hL : b * (∑' i, (longWidths s).indicator f i) ≤ 400*(964/1000:ℝ)^s := by
    refine (mul_le_mul_of_nonneg_left (indicator_abs_compare ha _) hb).trans ?_
    simpa only [longWidths, Set.indicator, Set.mem_ofPred_eq, habs] using hlong
  have hM : b * (∑' i, (windowWidths s).indicator f i) ≤ (597/1000:ℝ)*(973/1000:ℝ)^s := by
    apply (mul_le_mul_of_nonneg_left (le_abs_self _) hb).trans
    rw [tsum_window s (by omega)]
    have hrew : (∑ n ∈ capWindow s, f (n-1)) =
        ∑ n ∈ capWindow s,
          ((Six.poly s n).eval (-1) - (Free.poly n).eval (-1)) / (23:ℝ)^n := by
      apply Finset.sum_congr rfl
      intro n hn
      have hp := mem_capWindow.mp hn
      have hn0 : 0 < n := by omega
      have hu : 2*(n-1+1) ≤ s := by omega
      unfold f rowTerm
      rw [rowTail_eq_difference hu, Nat.sub_add_cancel hn0]
    rw [hrew]
    exact capped_window hs hreal
  change (1/20:ℝ) ≤ b * (∑' i, f i) at hlower
  rw [hpart, mul_add, mul_add] at hlower
  have hbad := total_error_real hs
  linarith

#print axioms nonSplit_of_tailBounds

end CapRationalEndpoint
