import KWTop
import Window

noncomputable section
namespace Semaev
variable {K : Type*} [Field K] {m r k n : ℕ}

def powers (k : ℕ) (z : K) : Fin k → K := fun l => z ^ l.val

def formsAt (z : K) (k : ℕ) (i : Fin n) (j : Fin m × Fin r) : Input m k → K :=
  binFrob (i.val + j.2.val) (block (powers k z) j.1)

def extend (v : Fin m → Fin r → Fin k → K) (j : Fin m × Fin r) : Input m k → K :=
  block (v j.1 j.2) j.1

theorem window_dot [Fintype K] (z : K) (hcard : Fintype.card K = 2^n)
    (hn : r+1 ≤ n) (v : Fin m → Fin r → Fin k → K)
    (i : Fin n) (b t : Fin m) (j a : Fin r) :
    (∑ x, extend v (b,j) x * formsAt z k i (t,a) x) =
      if t = b then ∑ l : Fin k, v b j l * (z ^ (2^(windowIndex hn i a).val)) ^ l.val
      else 0 := by
  rw [Fintype.sum_prod_type]
  have hs : ∀ l : Fin k, (z ^ l.val) ^ (2 ^ (i.val + a.val)) =
      (z ^ (2^(windowIndex hn i a).val)) ^ l.val := by
    intro l
    rw [windowIndex_val, ← pow_mul, mul_comm, pow_mul]
    have hp := FiniteField.pow_card_pow ((i.val + a.val) / n) z
    rw [hcard, ← pow_mul] at hp
    conv_lhs => rw [← Nat.mod_add_div (i.val + a.val) n, pow_add, mul_comm, pow_mul, hp]
  rw [Finset.sum_eq_single b]
  · by_cases h : t = b
    · subst t; simp [extend, block, formsAt, binFrob, powers, hs]
    · simp [extend, block, formsAt, binFrob, h, Ne.symm h]
  · intro t' _ ht
    simp [extend, block, ht]
  · simp

theorem isolate [Fintype K] [CharP K 2] (z : K) (hcard : Fintype.card K = 2^n)
    (hz : Function.Injective (fun i : Fin n => z ^ (2 ^ i.val)))
    (hr : 2 ≤ r) (hm : m = r+1) (hk : r+1 ≤ k) (hn : r+1 ≤ n)
    (hsize : n-1 ≤ m*(k-r)*r) (i : Fin n) :
    ∃ v : Fin m × Fin r → Input m k → K, ∀ t : Fin n,
      polar v (∏ j : Fin m × Fin r, lin (formsAt z k t j)) = if t = i then 1 else 0 := by
  obtain ⟨v,h1,h0⟩ := window_separator hr hm hk hn hsize _ hz i
  refine ⟨extend v, fun t => ?_⟩
  split
  · subst t
    apply polar_prod_eq_one
    rintro ⟨b,j⟩ ⟨b',a⟩
    rw [window_dot z hcard hn, h1]
    by_cases h : b' = b <;> simp [h]
  · rename_i hne
    obtain ⟨b,a,h⟩ := h0 t hne
    apply polar_prod_eq_zero _ _ (b,a)
    rintro ⟨s,j⟩
    rw [window_dot z hcard hn]
    split
    · subst s; exact h j
    · rfl

theorem leading_raised [CharP K 2] (z c : K) (i : Fin n) :
    (leading (powers k z) c m r) ^ (2 ^ i.val) =
      c ^ (2 ^ i.val) • ∏ j : Fin m × Fin r, lin (formsAt z k i j) := by
  rw [leading, smul_pow, ← Finset.prod_pow, Fintype.prod_prod_type]
  simp only [lin_pow_mersenne_frobenius, formsAt]
end Semaev
