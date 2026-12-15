import RmLP

noncomputable section
namespace Reuse

/-- Rank averages preserve each feasibility inequality by linearity. -/
theorem load_av {n : ℕ} {V R : Type} [Fintype V] [LinearOrder V] [Fintype R]
    (D : RankKit R) (p : Fin (n+1) → ℝ)
    (x : (V → R) → Fin n → ℝ) (hf : ∀ r t, load p (x r) t ≤ 1) (t : Fin n) :
    load p (fun s => D.av (fun r => x r s)) t ≤ 1 := by
  have m : D.av (fun r => load p (x r) t) ≤ D.av (fun _ : V → R => 1) :=
    D.av_mono (fun r => hf r t)
  simpa only [load, D.av_add, D.av_sum, D.av_mul', D.av_const] using m

/-- The scan dominates the retained part of a feasible row, even for fractional masks. -/
theorem scan_mask {n : ℕ} (p : Fin (n+1) → ℝ) (x h m : Fin n → ℝ)
    (pn : ∀ d, 0 ≤ p d) (ps : ∑ d, p d = 1)
    (xn : ∀ t, 0 ≤ x t) (hn : ∀ t, 0 ≤ h t) (hf : ∀ t, load p h t ≤ 1)
    (mn : ∀ t, 0 ≤ m t) (mu : ∀ t, m t ≤ 1)
    (xf : ∀ t, h t ≠ 0 → m t ≠ 0 → load p x t = 1) :
    ∑ t, h t * m t ≤ ∑ t, x t := by
  apply scan_bound p _ _ pn ps xn (fun t => mul_nonneg (hn t) (mn t))
  · intro t
    exact (load_mono p _ h pn (fun u => mul_le_of_le_one_right (hn u) (mu u)) t).trans (hf t)
  · intro t ne
    exact xf t (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne)

end Reuse
