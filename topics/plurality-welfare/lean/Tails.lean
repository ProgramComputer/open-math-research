import Block
import Rare

noncomputable section
namespace Vote
variable {n m : ℕ}

theorem fair_tail (m r : ℕ) :
    1 - reach (1/2) m r ≤ (2:ℝ)^r*(3/4:ℝ)^m := by
  induction m generalizing r with
  | zero =>
    have a := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := r)
    rw [pow_zero, mul_one]
    linarith only [a,(bounds (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) 0 r).1]
  | succ m ih =>
    cases r with
    | zero => rw [reach, sub_self]; positivity
    | succ r =>
      rw [reach, pow_succ, pow_succ (3/4:ℝ)]
      have a := ih (r+1)
      rw [pow_succ] at a
      linarith only [a,ih r]

theorem reflect (m r s : ℕ) (h : r+s = m+1) :
    reach (1/2) m r = 1 - reach (1/2) m s := by
  induction m generalizing r s with
  | zero =>
    have : r = 0 ∧ s = 1 ∨ r = 1 ∧ s = 0 := by omega
    rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [reach]
  | succ m ih =>
    cases r with
    | zero => rw [reach, impossible _ (by omega : m+1 < s),sub_zero]
    | succ r =>
      cases s with
      | zero => rw [impossible _ (by omega : m+1 < r+1), reach,sub_self]
      | succ s =>
        rw [reach]
        rw [show reach (1/2) (m+1) (s+1) =
          (1/2) * reach (1/2) m s + (1-1/2)*reach (1/2) m (s+1) from rfl]
        linarith only [ih r (s+1) (by omega), ih (r+1) s (by omega)]

theorem first_count (h : n < m) (x : Fin m) :
    top (block h) x = if x.val < n then 1 else 0 := by
  rw [top_sum]
  have e (i : Fin n) : (block h).rank i x = 1 ↔ x.val = i.val := by
    change blockRank i x = 1 ↔ _
    unfold blockRank
    split_ifs <;> omega
  simp_rw [e]
  split
  · rename_i hx
    rw [Finset.sum_eq_single (⟨x.val,hx⟩ : Fin n)]
    · simp
    · intro i _ hi
      apply ite_eq_right
      exact fun he => hi (Fin.ext he.symm)
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    apply ite_eq_right
    omega

def err (n m : ℕ) : ℝ := (2:ℝ)^n * (3/4:ℝ)^m

theorem private_cap (h : n < m) (x : Fin m) (hx : x.val < n) :
    above (block h) x (1/2) ≤ 1 + (n:ℝ)*err n m := by
  have step (i : Fin n) :
      reach (1/2) m ((block h).rank i x) ≤
      (if (block h).rank i x = 1 then 1 else 0 : ℝ) + err n m := by
    have e : 0 ≤ err n m := by unfold err; positivity
    split
    · exact le_trans (bounds (by norm_num) (by norm_num) _ _).2 (le_add_of_nonneg_right e)
    · rename_i g
      rw [zero_add]
      have hi : m+1-n ≤ (block h).rank i x := by
        change blockRank i x ≠ 1 at g
        change _ ≤ blockRank i x
        unfold blockRank at g ⊢
        split_ifs at * <;> omega
      apply le_trans (order (by norm_num) (by norm_num) m hi)
      rw [reflect m (m+1-n) n (by omega)]
      exact fair_tail m n
  have e := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  rw [Finset.sum_add_distrib, weighted, first_count, ite_eq_left hx] at e
  simpa [above] using e

theorem common_floor (h : n < m) (hn : 2 ≤ n) :
    (n:ℝ)*(1-err n m) ≤ above (block h) ⟨n,h⟩ (1/2) := by
  have s (i : Fin n) : 1-err n m ≤ reach (1/2) m ((block h).rank i ⟨n,h⟩) := by
    have a : (block h).rank i ⟨n,h⟩ = 2 := by
      change blockRank _ _ = _
      unfold blockRank
      dsimp
      split_ifs <;> omega
    rw [a]
    apply le_trans _ (order (by norm_num) (by norm_num) m hn)
    unfold err
    linarith only [fair_tail m n]
  simpa [above,mul_sub] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => s i)

end Vote
end
