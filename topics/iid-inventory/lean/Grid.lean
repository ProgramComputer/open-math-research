import OrderClaim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Work in units of 25 to the power of the remaining horizon. At a
fixed post-order level the unit purchase cost can be included in the
future cost by adding that level and subtracting the starting stock. -/
namespace Inventory

def loss (i : ℤ) := 2 * max i 0 + 17 * max (-i) 0

def post (n : ℕ) (v : ℤ → ℤ) (i : ℤ) : ℤ :=
  25^(n+1)*i + 24*(25^n*loss (i-2) + v (i-2)) + 25^n*loss (i-9) + v (i-9)

def grid : ℕ → ℤ → ℤ
  | 0, _ => 0
  | n+1, i =>
    let g := post n (grid n)
    min (g i) (5*25^(n+1) + min (g (i+1)) (min (g (i+2)) (g (i+3)))) - 25^(n+1)*i

noncomputable section
def V (n : ℕ) (i : ℤ) : ℝ := grid n i
def G (n : ℕ) (i : ℤ) : ℝ := post n (grid n) i
def W (n : ℕ) : ℝ := 25^n
def F (n : ℕ) (i : ℤ) := V (n+1) i + W (n+1)*i

theorem width (n : ℕ) : W (n+1) = W n * 25 := pow_succ _ _

theorem grid_eq (n : ℕ) (i : ℤ) :
    F n i = min (G n i) (5*W (n+1) + min (G n (i+1)) (min (G n (i+2)) (G n (i+3)))) := by
  unfold F V W G
  rw [grid]
  simp only [Int.cast_sub,Int.cast_min,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  exact sub_add_cancel _ _

theorem stay (n : ℕ) (i : ℤ) : F n i ≤ G n i := by
  rw [grid_eq]
  exact min_le_left _ _

theorem enter (n : ℕ) (i k : ℤ) (h₀ : 0 ≤ k) (h₁ : k ≤ 3) :
    F n i ≤ 5*W (n+1) + G n (i+k) := by
  have low : 0 ≤ W (n+1) := pow_nonneg (by norm_num : (0:ℝ) ≤ 25) _
  have hs := stay n i
  rw [grid_eq]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
  · rw [add_zero]
    rw [grid_eq] at hs
    linarith
  · exact (min_le_right _ _).trans (add_le_add_right (min_le_left _ _) _)
  · exact (min_le_right _ _).trans (add_le_add_right
      ((min_le_right _ _).trans (min_le_left _ _)) _)
  · exact (min_le_right _ _).trans (add_le_add_right
      ((min_le_right _ _).trans (min_le_right _ _)) _)

end
end Inventory
