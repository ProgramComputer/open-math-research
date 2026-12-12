import OneFinite
namespace OneLadder
noncomputable section

private theorem middle (k : ℕ) (x : ℝ) (hx : 1/20 ≤ x) (hr : x ≤ 1) :
    0 < delta (k+5) x ∧ 0 < delta (k+6) x ∧ 0 < delta (k+7) x := by
  induction k with
  | zero => exact ⟨finite_delta_5 _ hx hr, finite_delta_6 _ hx hr, finite_delta_7 _ hx hr⟩
  | succ k ih =>
    refine ⟨ih.2.1,ih.2.2,?_⟩
    rw [drec (k+5)]
    exact add_pos (add_pos (mul_pos (by linarith) ih.2.2)
      (mul_pos (by linarith) ih.2.1)) ih.1

theorem delta_pos (n : ℕ) (x : ℝ) (hx : (bound (n+1))⁻¹ ≤ x) : 0 < delta n x := by
  rcases le_total 1 x with h|h
  · exact (tail_large n x h).1
  rcases lt_or_ge n 5 with hn|hn
  · interval_cases n
    · exact finite_delta_0 _ (by norm_num [bound] at hx ⊢; linarith) h
    · exact finite_delta_1 _ (by norm_num [bound] at hx ⊢; linarith) h
    · exact finite_delta_2 _ (by norm_num [bound] at hx ⊢; linarith) h
    · exact finite_delta_3 _ (by norm_num [bound] at hx ⊢; linarith) h
    · exact finite_delta_4 _ (by norm_num [bound] at hx ⊢; linarith) h
  · obtain ⟨k,rfl⟩ : ∃ k, n=k+5 := ⟨n-5,by omega⟩
    exact (middle k x (by simpa [bound,one_div] using hx) h).1

end
end OneLadder
