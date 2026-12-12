import CapOriginalEndpoint
import CapEndpointWindow
import CapCorrection

noncomputable section

namespace CapRationalEndpoint

/-- If every original capped row in the exact finite window splits, its
weighted signed correction is at most the endpoint term in `CapRates.totalError`. -/
theorem capped_window {s : ℕ} (hs : 266 ≤ s)
    (hreal : ∀ n ∈ capWindow s, (Six.poly s n).Splits) :
    (101/50:ℝ)^s * |∑ n ∈ capWindow s,
      ((Six.poly s n).eval (-1) - (Free.poly n).eval (-1)) / 23^n| ≤
      (597/1000:ℝ)*(973/1000:ℝ)^s := by
  apply abs_window_of_rows
  intro n hn
  obtain ⟨hl, hu⟩ := mem_capWindow.mp hn
  exact signed_difference_bound (by omega) hu (hreal n hn)

/-- The equivalent bound expressed in the literal marked coefficients used
in the signed tail rather than as a difference of graph polynomial values. -/
theorem marked_window_of_splits {s : ℕ} (hs : 266 ≤ s)
    (hreal : ∀ n ∈ capWindow s, (Six.poly s n).Splits) :
    (101/50:ℝ)^s * |∑ n ∈ capWindow s,
      (∑ k ∈ Finset.Ioc s (3*n-2), Six.markedAtSize ℝ (Six.grid n) k) / 23^n| ≤
      (597/1000:ℝ)*(973/1000:ℝ)^s := by
  have heq : ∀ n ∈ capWindow s, (Six.poly s n).eval (-1) - (Free.poly n).eval (-1) =
      ∑ k ∈ Finset.Ioc s (3*n-2), Six.markedAtSize ℝ (Six.grid n) k := by
    intro n hn
    have hu := (mem_capWindow.mp hn).2
    exact Six.eval_neg_one_sub_free_eq_marked_tail_of_length s n (by omega)
  have hsum : (∑ n ∈ capWindow s,
      ((Six.poly s n).eval (-1) - (Free.poly n).eval (-1)) / (23:ℝ)^n) =
      ∑ n ∈ capWindow s,
        (∑ k ∈ Finset.Ioc s (3*n-2), Six.markedAtSize ℝ (Six.grid n) k) / 23^n :=
    Finset.sum_congr rfl (fun n hn => by rw [heq n hn])
  rw [← hsum]
  exact capped_window hs hreal

#print axioms capped_window
#print axioms marked_window_of_splits

end CapRationalEndpoint
