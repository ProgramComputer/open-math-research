import Support

noncomputable section
namespace Mixing
open Finset

/-! A block with k symbols and j first actions has three statistics.
Appending the second action multiplies each by b. Replacing that last
symbol by a first action gives the forward differences below. -/
def prodW (a b : ℝ) : ℕ → ℕ → ℝ
  | k, 0 => b^k
  | 0, _+1 => 0
  | k+1, j+1 => a*prodW a b k j

def difW (a b : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | 0, _+1 => 0
  | k+1, j+1 => b*difW a b k j + prodW a b k j

def costW (a b : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | 0, _+1 => 0
  | k+1, j+1 => b*costW a b k j + difW a b k j

variable {a b : ℝ} {k j : ℕ}

lemma zeros (a b : ℝ) (h : j ≤ k) :
    prodW a b (k+1) j = b*prodW a b k j ∧
    difW a b (k+1) j = b*difW a b k j ∧
    costW a b (k+1) j = b*costW a b k j := by
  induction k generalizing j with
  | zero =>
    have hj : j = 0 := by omega
    simp [hj, prodW, difW, costW]
  | succ k ih =>
    cases j with
    | zero => simp [prodW, difW, costW, pow_succ, mul_comm]
    | succ j =>
      obtain ⟨hp, hd, hc⟩ := ih (j:=j) (by omega)
      simp only [prodW, difW, costW, hp, hd, hc]
      constructor
      · ring
      · constructor <;> ring

lemma prodW_nn (ha : 0 ≤ a) (hb : 0 ≤ b) (k j : ℕ) : 0 ≤ prodW a b k j := by
  induction k generalizing j with
  | zero => cases j <;> simp [prodW]
  | succ k ih =>
    cases j with
    | zero => rw [prodW]; exact pow_nonneg hb _
    | succ j => rw [prodW]; exact mul_nonneg ha (ih j)

lemma difW_mono (ha : 0 ≤ a) (hb : 0 ≤ b) {i : ℕ} (hi : i ≤ j) (hj : j ≤ k) :
    difW a b k i ≤ difW a b k j := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases e : i = j+1
    · exact le_of_eq (congrArg (difW a b k) e)
    have h := ih (by omega) (by omega)
    refine h.trans ?_
    cases k with
    | zero => omega
    | succ k =>
      rw [(zeros a b (show j ≤ k by omega)).2.1, difW]
      exact le_add_of_nonneg_right (prodW_nn ha hb k j)

lemma costW_step (a b : ℝ) (h : j ≤ k) :
    costW a b (k+1) (j+1) = costW a b (k+1) j + difW a b k j := by
  rw [(zeros a b h).2.2, costW]

lemma chord (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : j ≤ k) {i : ℕ} (hi : i ≤ k+1) :
    costW a b (k+1) j + ((i : ℝ)-j)*difW a b k j ≤ costW a b (k+1) i := by
  rcases le_total j i with h|h
  · induction i, h using Nat.le_induction with
    | base => simp
    | succ i h ih =>
      rw [costW_step a b (show i ≤ k by omega), Nat.cast_succ]
      linarith [ih (by omega), difW_mono ha hb h (show i ≤ k by omega)]
  · have aux (l : ℕ) (hl : i ≤ l) (he : l ≤ j) :
        costW a b (k+1) l + ((i : ℝ)-l)*difW a b k j ≤ costW a b (k+1) i := by
      induction l, hl using Nat.le_induction with
      | base => simp
      | succ l _ ih =>
        rw [costW_step a b (show l ≤ k by omega), Nat.cast_succ]
        linarith [ih (by omega), difW_mono ha hb (show l ≤ j by omega) hj]
    exact aux j h le_rfl

end Mixing
end
