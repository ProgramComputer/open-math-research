import Baseline

noncomputable section
namespace Query
open Finset

def part (n : ℕ) (t : OrderKey) (r : ℕ) : ℝ :=
  p*q^r * draw p (n-(r+1)) (score policy n t r)

theorem terminal (n : ℕ) (t : OrderKey) :
    q^n * (1 / (n:ℝ)) ≤ q^n * score policy n t n (fun _ => false) := by
  exact mul_le_mul_of_nonneg_left (eligible t _ (by omega)) (pow_nonneg qp.le n)

theorem standard {n r : ℕ} (t : OrderKey)
    (h : ¬ (9 ≤ n ∧ (r = 6 ∨ r = 8))) : uniformPart r ≤ part n t r :=
  mul_le_mul_of_nonneg_left (avg_ge (fun b => eligible t b h)) (prob_nonneg r)

theorem exceptional {n : ℕ} {t : OrderKey} (hn : 9 ≤ n) (ht : Function.Injective t) :
    uniformPart 6 + uniformPart 8 + p*q^6/4332 ≤ part n t 6 + part n t 8 := by
  have h : uniformPart 6 + uniformPart 8 + p*q^6/4332 ≤
      p*q^6 * lowSix t + p*q^8 * lowEight t := by
    simpa only [uniformPart,Nat.cast_ofNat] using combine t
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (six_bound hn ht) (prob_nonneg 6))
    (mul_le_mul_of_nonneg_left (eight_bound hn ht) (prob_nonneg 8)))

theorem parts {n : ℕ} {t : OrderKey} (hn : 9 ≤ n) (ht : Function.Injective t) :
    (∑ r ∈ range n, uniformPart r) + p*q^6/4332 ≤ ∑ r ∈ range n, part n t r := by
  let rest := ((range n).erase 6).erase 8
  have eq (f : ℕ → ℝ) : (∑ i ∈ range n, f i) = f 6 + f 8 + ∑ i ∈ rest, f i := by
    have a := add_sum_erase (range n) f (mem_range.mpr (by omega : 6 < n))
    have b := add_sum_erase ((range n).erase 6) f
      (mem_erase.mpr ⟨(by decide : (8:ℕ) ≠ 6), mem_range.mpr (by omega)⟩)
    rw [← a, ← b,add_assoc]
  have d : (∑ r ∈ rest, uniformPart r) ≤ ∑ r ∈ rest, part n t r := by
    apply sum_le_sum
    intro r hr
    simp only [rest,mem_erase] at hr
    exact standard t (by omega)
  rw [eq,eq (part n t)]
  linarith only [d,exceptional hn ht]

theorem lower (n : ℕ) (hn : 0 < n) (t : OrderKey) (ht : Function.Injective t) :
    9197 / 25000 ≤ chance policy p n t := by
  unfold chance
  rw [expand n (score policy n t)]
  by_cases large : 9 ≤ n
  · have h := large_num.trans (add_le_add (truncate hn) (le_refl _))
    unfold base at h
    rw [add_right_comm] at h
    exact h.trans (add_le_add (parts large ht) (terminal n t))
  · refine (small_num.trans (down hn (by omega : n ≤ 8))).trans ?_
    exact add_le_add (sum_le_sum (fun r _ => standard t (by omega))) (terminal n t)

end Query
end
