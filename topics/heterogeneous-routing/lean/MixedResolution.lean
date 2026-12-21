import MixedComparison
import MixedUnique
import MixedBalance
import MixedNecessary
import MixedSufficient
import MixedDeviation

open Finset
namespace Mixed

/-- At each positive total, a single set of balanced loads gives the maximum.
Equality of costs is equivalent to equality of aggregate loads. The maximizing
demand vectors are exactly those in a common interval, subject to their sum. -/
theorem classification {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {f g : Fin n → ℝ → ℝ} (hf : Regular f g) {T : ℝ} (ht : 0 < T) :
    ∃ y : Fin n → ℝ, (∀ j, 0 ≤ y j) ∧ (∑ j, y j) = T ∧ Balanced k f g y ∧
      (∃ Y : Fin k → Fin n → ℝ, Symmetric f T Y ∧ load Y = y) ∧
      (∀ X : Fin k → Fin n → ℝ, (∀ u j, 0 ≤ X u j) → (∑ j, load X j) = T →
        Nash f X → cost f (load X) ≤ cost f y ∧ (cost f (load X) = cost f y ↔ load X = y)) ∧
      (∀ d : Fin k → ℝ, (∑ u, d u) = T →
        ((∀ u, Band k T f g y (d u)) ↔
          ∃ X : Fin k → Fin n → ℝ, (∀ u i, 0 ≤ X u i) ∧ (∀ u, (∑ i, X u i) = d u) ∧
            Nash f X ∧ cost f (load X) = cost f y)) := by
  obtain ⟨y, hy, hyt, hb⟩ := balance hn (avg k f g) (avg_cont k hf) (avg_inc k hf) ht
  have hc (X : Fin k → Fin n → ℝ) (hx : ∀ u i, 0 ≤ X u i)
      (he : (∑ i, load X i) = T) (hN : Nash f X) :
      cost f (load X) ≤ cost f y ∧ (cost f (load X) = cost f y ↔ load X = y) := by
    rcases eq_or_ne (load X) y with heq | hne
    · simp [heq]
    have hlt := strict_comparison hk hf hx ((nash_iff hf hx).mp hN) hy hb (he.trans hyt.symm) hne
    exact ⟨hlt.le, iff_of_false hlt.ne hne⟩
  refine ⟨y, hy, hyt, hb, ?_, hc, ?_⟩
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hz : shift k T g y (T / k) = 0 := by simp [shift]
    have hint : Band k T f g y (T / k) := by
      constructor
      · intro j
        rw [hz, zero_mul, add_zero]
        exact div_nonneg (hy j) hk'.le
      · intro i j hi hj
        simpa only [hz, add_zero, hj, avg, zero_div, zero_mul] using hb i j hi
    have hsum : (∑ _u : Fin k, T / k) = T := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hk'.ne']
    obtain ⟨Y, hY, rows, hm, hload⟩ :=
      sufficient hk hf ht hy hyt hb (fun _ => T / k) hsum (fun _ => hint)
    exact ⟨Y, ⟨hY, rows, (nash_iff hf hY).mpr hm⟩, hload⟩
  · intro d hd
    constructor
    · intro h
      obtain ⟨X, hx, rows, hm, he⟩ := sufficient hk hf ht hy hyt hb d hd h
      exact ⟨X, hx, rows, (nash_iff hf hx).mpr hm, by rw [he]⟩
    · rintro ⟨X, hx, rows, hN, he⟩ u
      have hsum : (∑ j, load X j) = T := by
        unfold load
        rw [sum_comm]
        exact (sum_congr rfl (fun a _ => rows a)).trans hd
      rw [← rows u]
      exact necessary hk hf ht hyt hb hx ((nash_iff hf hx).mp hN) ((hc X hx hsum hN).2.mp he) u

/-- Brun and Doncel, section 6.3, heterogeneous link latencies. -/
theorem resolution : Claim := by
  intro k n hk hn f g hf T ht
  obtain ⟨y, _, _, _, ⟨Y, hY, hL⟩, hcost, _⟩ := classification hk hn hf ht
  refine ⟨⟨Y, hY⟩, ?_⟩
  intro Z hZ X hx hT hN
  have he := unique_load hf hZ.1 hY.1 ((nash_iff hf hZ.1).mp hZ.2.2)
    ((nash_iff hf hY.1).mp hY.2.2) (fun u => (hZ.2.1 u).trans (hY.2.1 u).symm)
  rw [he, hL]
  exact (hcost X hx hT hN).1

#print axioms classification
#print axioms resolution
end Mixed
