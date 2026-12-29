import Online
import Offline
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace ECT

/-- At each fixed processor count in the tail, choose enough repetitions
to absorb any proposed additive term. -/
lemma margin {n : ℕ} (hn : 12 ≤ n) (b : ℝ) :
    ∃ q : ℕ, 0 < q ∧ 58/25 * (1355*(n:ℝ)^2*q) + b < epoch n (q*(25*n)) := by
  obtain ⟨q, hq⟩ := exists_nat_gt (max b 0)
  have hq0 := (le_max_right b 0).trans_lt hq
  have hn' : (12:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨q, by exact_mod_cast hq0, ?_⟩
  have hd : 1 ≤ ((160*(n:ℝ)-1875)*n)/25 := by
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-12 by linarith)
      (show 0 ≤ 160*(n:ℝ)-1875 by linarith)]
  have hl := mul_le_mul_of_nonneg_right hd hq0.le
  unfold epoch
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  linarith [(le_max_left b 0).trans_lt hq]

theorem resolution : Claim := by
  refine ⟨by norm_num, ?_⟩
  intro n hn
  constructor
  · intro q hq
    exact ⟨⟨serial n, serial_feasible hn _, offline hn hq⟩,
      ⟨reference n, realised hn _⟩, fun _ => runtime hn (by positivity)⟩
  · intro ht b
    obtain ⟨q,hq,hgap⟩ := margin ht b
    refine ⟨q,hq,serial n,1355*(n:ℝ)^2*q,serial_feasible hn _,offline hn hq,?_⟩
    intro g hg hd
    obtain ⟨i,hi,j,hend⟩ := (runtime hn (by positivity) hg).2
    exact hgap.not_ge (hend ▸ hd i hi j)

#print axioms resolution
end ECT
