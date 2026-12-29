import Periodic
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace Machine
open Finset

theorem mixture (L : Lottery) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (n : ℕ) :
    expected L x n ≤ (n : ℝ) * gain + 5 := by
  calc
    expected L x n ≤ ∑ p ∈ L.words n, L.prob n p * ((n : ℝ) * gain + 5) :=
      sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (upper p hx hu n) (L.nonneg n p hp)
    _ = _ := by rw [← sum_mul, L.one, one_mul]

/-- A uniform finite-horizon bound excludes every larger eventual lower average. -/
theorem cap {f : ℕ → ℝ} (h : ∀ n : ℕ, f n ≤ (n : ℝ) * gain + 5) :
    gain ∈ upperBounds (eventualLower f) := by
  rintro r ⟨m,hm⟩
  by_contra! z
  have a : 0 < r - gain := sub_pos.mpr z
  obtain ⟨N,hN⟩ := exists_nat_gt (5 / (r - gain))
  let n := N + m + 1
  have b := (div_lt_iff₀ a).mp (hN.trans_le (Nat.cast_le.mpr (show N ≤ n by omega)))
  have q : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have c := (le_div_iff₀ q).mp (hm n (by omega))
  linarith only [b,c,h n]

theorem attainment {f : ℕ → ℝ}
    (lo : ∀ n : ℕ, (n : ℝ) * gain - 5 ≤ f n)
    (hi : ∀ n : ℕ, f n ≤ (n : ℝ) * gain + 5) :
    IsLUB (eventualLower f) gain := by
  refine ⟨cap hi, ?_⟩
  intro r hr
  by_contra! z
  let b := (gain + r) / 2
  have a : 0 < gain - b := by unfold b; linarith only [z]
  obtain ⟨N,hN⟩ := exists_nat_gt (5 / (gain - b))
  have w : b ∈ eventualLower f := by
    refine ⟨N+1, ?_⟩
    intro n hn
    have c := (div_lt_iff₀ a).mp (hN.trans_le (Nat.cast_le.mpr (show N ≤ n by omega)))
    apply (le_div_iff₀ (Nat.cast_pos.mpr (show 0 < n by omega) : (0 : ℝ) < n)).mpr
    linarith only [lo n,c]
  have t : b ≤ r := hr w
  unfold b at t
  linarith only [z,t]

theorem resolution : Claim := by
  intro x hx hu
  exact ⟨attainment (lower_cycle hx hu) (upper cycle hx hu),
    fun p => cap (upper p hx hu),fun L => cap (mixture L hx hu),
    lower_cycle hx hu,fun p => upper p hx hu,fun L => mixture L hx hu⟩

#print axioms resolution

end Machine
end
