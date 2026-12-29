import Reach

noncomputable section
namespace Vote
variable {n m : ℕ} {p : ℝ} (P : Profile n m) (x : Fin m)

theorem above_bounds (hp : 0 ≤ p) (h : p ≤ 1) :
    0 ≤ above P x p ∧ above P x p ≤ n := by
  constructor
  · exact Finset.sum_nonneg fun i _ => (bounds hp h _ _).1
  · unfold above
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun (i : Fin n) _ => (bounds hp h m (P.rank i x)).2))

theorem rounded_bdd (D : Law) : BddAbove (Set.range (rounded P x D)) := by
  refine ⟨(n : ℝ), ?_⟩
  rintro _ ⟨N, rfl⟩
  by_cases h : N = 0
  · simp [h, rounded]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h) : (0:ℝ) < N)).mpr
  have a (j : ℕ) := D.good (((j:ℝ)+1)/N)
  simpa [mul_comm] using (Finset.sum_le_sum (s := Finset.range N)
    fun j _ => (above_bounds P x (a j).1 (a j).2).2)

theorem safe_of_levels {c : ℝ} (hc : 0 < c)
    (test : ∀ y p, 0 ≤ p → p ≤ 1 → c * above P y p ≤ above P x p) :
    safe P x c := by
  intro D y
  rw [mul_comm, ← le_div_iff₀ hc]
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨N,rfl⟩
  rw [le_div_iff₀ hc, mul_comm]
  apply le_trans _ (le_csSup (rounded_bdd P x D) (Set.mem_range_self N))
  unfold rounded
  rw [← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact Finset.sum_le_sum fun j _ => test y _ (D.good _).1 (D.good _).2

def coin (p : ℝ) (hp : 0 ≤ p) (h : p ≤ 1) : Law :=
  ⟨fun _ => p, fun _ => ⟨hp,h⟩, fun _ _ _ => le_rfl⟩

theorem coin_score (hp : 0 ≤ p) (h : p ≤ 1) :
    welfare P x (coin p hp h) = above P x p := by
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨N,rfl⟩
    by_cases e : N = 0
    · simpa [rounded, e] using (above_bounds P x hp h).1
    simp [rounded, coin, mul_div_cancel_left₀, e]
  · simpa [welfare, rounded, coin] using (le_csSup (rounded_bdd P x (coin p hp h))
      (Set.mem_range_self 1))

end Vote
end
