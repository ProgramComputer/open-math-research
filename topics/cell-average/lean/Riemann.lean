import CellPoly

/-! Positivity of the moment formula via finite right-endpoint sums. -/
noncomputable section
namespace CellAverage

def sample (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, f (((i:ℝ)+1)/n)

theorem power_inc (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    (k+1:ℝ) * x^k * (y-x) ≤ y^(k+1)-x^(k+1) ∧
    y^(k+1)-x^(k+1) ≤ (k+1:ℝ) * y^k * (y-x) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hy := hx.trans h
    have hd := sub_nonneg.mpr h
    have h1 := mul_le_mul_of_nonneg_left ih.1 hx
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h (k+1)) hd
    have h3 := mul_le_mul_of_nonneg_left ih.2 hy
    push_cast
    simp only [pow_succ] at h1 h2 h3 ⊢
    constructor
    · linarith only [h1,h2]
    · linarith only [h2,h3]

open Finset

theorem power_estimate (k n : ℕ) (hn : 0 < n) :
    |sample n (fun x => x^k) - n * (1 / ((k:ℝ)+1))| ≤ 1 := by
  have h : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have l : 0 < (k:ℝ)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  let g : ℕ → ℝ := fun i => (i:ℝ)/n
  let f : ℕ → ℝ := fun i => n * (g i)^(k+1) / ((k:ℝ)+1)
  have gf (i : ℕ) : (g i)^k ≤ f (i+1) - f i ∧ f (i+1) - f i ≤ (g (i+1))^k := by
    have hx : 0 ≤ g i := div_nonneg (Nat.cast_nonneg _) h.le
    have u : g (i+1) - g i = 1 / (n:ℝ) := by
      simp [g, ← sub_div]
    have hy : g i ≤ g (i+1) := sub_nonneg.mp (u.symm ▸ (one_div_nonneg.mpr h.le))
    obtain ⟨e,d⟩ := power_inc k hx hy
    rw [u] at e d
    dsimp only [f]
    field_simp at e d ⊢
    constructor
    · linarith only [e]
    · linarith only [d]
  have v : (∑ i ∈ range n, (f (i+1)-f i)) = n * (1 / ((k:ℝ)+1)) := by
    rw [sum_range_sub]
    simp [f, g, zero_pow, div_eq_mul_inv, h.ne']
  have low := sum_le_sum (s:=range n) (fun i _ => (gf i).1)
  have upp := sum_le_sum (s:=range n) (fun i _ => (gf i).2)
  rw [v] at low upp
  have t := sum_range_sub (fun i => g i ^ k) n
  rw [sum_sub_distrib] at t
  have hv : g n = 1 := div_self h.ne'
  rw [hv,one_pow] at t
  have he : sample n (fun x => x^k) = ∑ i ∈ range n, g (i+1)^k := by
    simp [sample,g]
  rw [he,abs_le]
  have h0 : 0 ≤ g 0 ^ k := pow_nonneg (div_nonneg (Nat.cast_nonneg _) h.le) k
  constructor <;> linarith only [low,upp,t,h0]

end CellAverage
