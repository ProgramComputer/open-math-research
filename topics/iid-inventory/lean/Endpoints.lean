import Lower

namespace Inventory
open Plan

/- Six integer post-order values suffice for every real first order
at the three initial stocks. The table entries include the unit cost
of the entire post-order level, with no setup fee. -/
set_option maxHeartbeats 3000000 in
theorem endpoints : G 2 1 = 942275 ∧ G 2 2 = 656025 ∧ G 2 3 = 600775 ∧
    G 2 4 = 578525 ∧ G 2 5 = 586275 ∧ G 2 6 = 522025 := by
  have g : post 2 (grid 2) 1 = 942275 ∧ post 2 (grid 2) 2 = 656025 ∧
      post 2 (grid 2) 3 = 600775 ∧ post 2 (grid 2) 4 = 578525 ∧
      post 2 (grid 2) 5 = 586275 ∧ post 2 (grid 2) 6 = 522025 := by decide +kernel
  unfold G
  exact_mod_cast g

theorem zeroBound (i : ℤ) (p : Plan 3) (h : legal p) (e : root p = 0) :
    G 2 i - 15625*(i:ℝ) ≤ 15625 * cost i p := by
  cases p with
  | order q a b =>
    change q = 0 at e
    subst q
    have g := action a b (bound a h.2.2.1) (bound b h.2.2.2)
      i 0 i 0 le_rfl (by norm_num) rfl
    norm_num [purchase,W,line,mix] at g
    linarith only [g]

/-- If the claimed affine lower bound holds at the four integer
endpoints (charging a setup even at zero), interpolation suffices
for every strictly positive order. -/
theorem positiveBound (i : ℤ) (a r : ℝ)
    (ends : ∀ k : ℤ, 0 ≤ k → k ≤ 3 →
      a + r*(3-(k:ℝ)) ≤ 15625*(5-(i:ℝ)) + G 2 (i+k))
    (p : Plan 3) (h : legal p) (e : 0 < root p) :
    a + r*(3-root p) ≤ 15625 * cost i p := by
  cases p with
  | order q b c =>
    change 0 < q at e
    obtain ⟨k,z,k₀,k₁,z₀,z₁,eq⟩ := segment h.1 h.2.1
    have g := action b c (bound b h.2.2.1) (bound c h.2.2.2)
      i q (i+k) z z₀ z₁ (by rw [eq];push_cast;ring)
    have t := mul_le_mul_of_nonneg_left (ends k k₀ (by omega)) (sub_nonneg.mpr z₁)
    have s := mul_le_mul_of_nonneg_left (ends (k+1) (by omega) (by omega)) z₀
    rw [purchase,ite_eq_right_iff.mpr (fun w => (e.ne' w).elim)] at g
    norm_num only [W,show (25:ℝ)^(2+1) = 15625 by norm_num] at g
    unfold line mix at g
    rw [add_assoc i k 1] at g
    rw [Int.cast_add,Int.cast_one] at s
    rw [root]
    linarith only [t,s,g,congrArg (fun y => r*y) eq]

end Inventory
