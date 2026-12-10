import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.ModEq

namespace Semaev

open scoped BigOperators
open Polynomial

private def rotateIndex {n : ℕ} (i : Fin n) (a : ℕ) : Fin n :=
  ⟨(i.val + a) % n, Nat.mod_lt _ (by have := i.isLt; omega)⟩

/-- The position at offset `a` from the beginning `i` of a cyclic window. -/
def windowIndex {n r : ℕ} (_hn : r + 1 ≤ n) (i : Fin n) (a : Fin r) : Fin n :=
  rotateIndex i a.val

@[simp] theorem windowIndex_val {n r : ℕ} (hn : r + 1 ≤ n) (i : Fin n) (a : Fin r) :
    (windowIndex hn i a).val = (i.val + a.val) % n := rfl

private theorem rotateIndex_injective {n a b : ℕ} (i : Fin n) (ha : a < n) (hb : b < n)
    (h : rotateIndex i a = rotateIndex i b) : a = b := by
  have hmod : i.val + a ≡ i.val + b [MOD n] := congrArg Fin.val h
  have hab := Nat.ModEq.add_left_cancel' i.val hmod
  change a % n = b % n at hab
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hab

private theorem positiveOffset {n : ℕ} (i i' : Fin n) (hne : i' ≠ i) :
    ∃ d : ℕ, 0 < d ∧ d < n ∧ rotateIndex i d = i' := by
  have hi := i.isLt
  have hi' := i'.isLt
  have hval : i'.val ≠ i.val := fun h => hne (Fin.ext h)
  by_cases h : i.val ≤ i'.val
  · refine ⟨i'.val - i.val, by omega, by omega, Fin.ext ?_⟩
    change (i.val + (i'.val - i.val)) % n = i'.val
    rw [show i.val + (i'.val - i.val) = i'.val by omega, Nat.mod_eq_of_lt hi']
  · refine ⟨n + i'.val - i.val, by omega, by omega, Fin.ext ?_⟩
    change (i.val + (n + i'.val - i.val)) % n = i'.val
    rw [show i.val + (n + i'.val - i.val) = i'.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi']

private def selectedOffset (n r k : ℕ) {m : ℕ} (b : Fin m) (e : Fin (k - r)) : ℕ :=
  min ((b.val * (k - r) + e.val + 1) * r) (n - 1)

private theorem selectedOffset_ge {n r k m : ℕ} (hn : r + 1 ≤ n)
    (b : Fin m) (e : Fin (k - r)) : r ≤ selectedOffset n r k b e := by
  apply le_min
  · have := Nat.mul_le_mul_right r (show 1 ≤ b.val * (k-r) + e.val + 1 by omega)
    simpa using this
  · omega

private theorem selectedOffset_lt {n r k m : ℕ} (hn : r + 1 ≤ n)
    (b : Fin m) (e : Fin (k - r)) : selectedOffset n r k b e < n := by
  have := min_le_right ((b.val * (k - r) + e.val + 1) * r) (n - 1)
  unfold selectedOffset
  omega

private theorem window_hits_selected {n m r k : ℕ} (hr : 0 < r) (hk : r + 1 ≤ k)
    (hn : r + 1 ≤ n) (hsize : n - 1 ≤ m * (k - r) * r)
    (i i' : Fin n) (hne : i' ≠ i) :
    ∃ (b : Fin m) (e : Fin (k - r)) (a : Fin r),
      windowIndex hn i' a = rotateIndex i (selectedOffset n r k b e) := by
  obtain ⟨d, hd, hdn, hi'⟩ := positiveOffset i i' hne
  let t := (d - 1) / r
  have hlt : t < m * (k - r) := (Nat.div_lt_iff_lt_mul hr).2 (by omega)
  have hkr : 0 < k - r := by omega
  let b : Fin m := ⟨t / (k - r), (Nat.div_lt_iff_lt_mul hkr).2 hlt⟩
  let e : Fin (k - r) := ⟨t % (k - r), Nat.mod_lt _ hkr⟩
  have hb : b.val * (k - r) + e.val = t := by
    simpa [b, e, Nat.mul_comm] using Nat.div_add_mod t (k - r)
  let s := selectedOffset n r k b e
  have hs : s = min ((t + 1) * r) (n - 1) := by simp [s, selectedOffset, hb]
  have hts : (t + 1) * r = t * r + r := by rw [Nat.add_mul, Nat.one_mul]
  have hle : d ≤ s := by
    rw [hs]
    apply le_min
    · have h := Nat.lt_mul_div_succ (d - 1) hr
      rw [Nat.mul_comm] at h
      change d - 1 < (t + 1) * r at h
      omega
    · omega
  have hlt : s < d + r := by
    have hbase : t * r ≤ d - 1 := Nat.div_mul_le_self (d - 1) r
    have hmin : s ≤ (t + 1) * r := hs ▸ min_le_left _ _
    omega
  let a : Fin r := ⟨s - d, by omega⟩
  refine ⟨b, e, a, ?_⟩
  rw [← hi']
  apply Fin.ext
  change ((i.val + d) % n + (s - d)) % n = (i.val + s) % n
  rw [Nat.mod_add_mod, Nat.add_assoc, show d + (s - d) = s by omega]

private theorem eval_prod_linear {K : Type*} [Field K] {α : Type*}
    (s : Finset α) (f : α → K) (x : K) :
    eval x (∏ a ∈ s, (X - C (f a))) = ∏ a ∈ s, (x - f a) := by
  change evalRingHom x (∏ a ∈ s, (X - C (f a))) = _
  rw [map_prod]
  simp

private theorem natDegree_prod_linear {K : Type*} [Field K] {α : Type*}
    (s : Finset α) (f : α → K) :
    (∏ a ∈ s, (X - C (f a))).natDegree ≤ s.card := by
  apply (natDegree_prod_le s (fun a => X - C (f a))).trans
  simp

/-- An interpolation basis on any cyclic window, with every other window containing a
selected position where one whole block of interpolation polynomials vanishes. -/
theorem window_separator {K : Type*} [Field K] {n m r k : ℕ}
    (hr : 2 ≤ r) (_hm : m = r + 1) (hk : r + 1 ≤ k) (hn : r + 1 ≤ n)
    (hsize : n - 1 ≤ m * (k - r) * r) (z : Fin n → K) (hz : Function.Injective z)
    (i : Fin n) :
    ∃ v : Fin m → Fin r → Fin k → K,
      (∀ b j a, (∑ l : Fin k, v b j l * z (windowIndex hn i a) ^ l.val) =
        if a = j then 1 else 0) ∧
      (∀ i' : Fin n, i' ≠ i → ∃ (b : Fin m) (a : Fin r), ∀ j,
        (∑ l : Fin k, v b j l * z (windowIndex hn i' a) ^ l.val) = 0) := by
  classical
  let target (a : Fin r) := z (windowIndex hn i a)
  let extra (b : Fin m) (e : Fin (k - r)) := z (rotateIndex i (selectedOffset n r k b e))
  let raw (b : Fin m) (j : Fin r) : Polynomial K :=
    (∏ a ∈ Finset.univ.erase j, (X - C (target a))) *
      (∏ e : Fin (k - r), (X - C (extra b e)))
  have heval (b : Fin m) (j : Fin r) (x : K) :
      eval x (raw b j) = (∏ a ∈ Finset.univ.erase j, (x - target a)) *
        (∏ e : Fin (k - r), (x - extra b e)) := by
    simp only [raw, eval_mul, eval_prod_linear]
  have hnonzero (b : Fin m) (j : Fin r) : eval (target j) (raw b j) ≠ 0 := by
    rw [heval]
    apply mul_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro a ha
      have haj := (Finset.mem_erase.mp ha).1
      apply sub_ne_zero.mpr
      intro h
      apply haj
      apply Fin.ext
      apply (rotateIndex_injective i ?_ ?_ (hz h)).symm
      all_goals have ha' := a.isLt; have hj' := j.isLt; omega
    · apply Finset.prod_ne_zero_iff.mpr
      intro e _
      apply sub_ne_zero.mpr
      intro h
      have hj := j.isLt
      have hge := selectedOffset_ge hn b e
      have heq := rotateIndex_injective i (show j.val < n by omega)
        (selectedOffset_lt hn b e) (hz h)
      omega
  let basis (b : Fin m) (j : Fin r) : Polynomial K :=
    C ((eval (target j) (raw b j))⁻¹) * raw b j
  have hdeg (b : Fin m) (j : Fin r) : (basis b j).natDegree < k := by
    have hleft : (∏ a ∈ Finset.univ.erase j, (X - C (target a))).natDegree ≤ r - 1 := by
      have hcard : (Finset.univ.erase j).card = r - 1 := by
        simp [Finset.card_erase_of_mem]
      exact hcard ▸ natDegree_prod_linear _ target
    have hright : (∏ e : Fin (k - r), (X - C (extra b e))).natDegree ≤ k - r := by
      have h := natDegree_prod_linear Finset.univ (extra b)
      simpa only [Finset.card_univ, Fintype.card_fin] using h
    have hraw := le_trans (natDegree_mul_le (p := ∏ a ∈ Finset.univ.erase j, (X - C (target a)))
      (q := ∏ e : Fin (k - r), (X - C (extra b e)))) (Nat.add_le_add hleft hright)
    have hfull := natDegree_mul_le (p := C ((eval (target j) (raw b j))⁻¹)) (q := raw b j)
    rw [natDegree_C, zero_add] at hfull
    change (basis b j).natDegree ≤ (raw b j).natDegree at hfull
    change (raw b j).natDegree ≤ r - 1 + (k - r) at hraw
    omega
  have hbasis (b : Fin m) (j : Fin r) (x : K) :
      (∑ l : Fin k, (basis b j).coeff l.val * x ^ l.val) =
        (eval (target j) (raw b j))⁻¹ * eval x (raw b j) := by
    rw [Fin.sum_univ_eq_sum_range (fun l => (basis b j).coeff l * x ^ l) k,
      ← eval_eq_sum_range' (hdeg b j)]
    exact eval_C_mul
  refine ⟨fun b j l => (basis b j).coeff l.val, ?_, ?_⟩
  · intro b j a
    change (∑ l : Fin k, (basis b j).coeff l.val * target a ^ l.val) = _
    rw [hbasis]
    split_ifs with h
    · subst a
      exact inv_mul_cancel₀ (hnonzero b j)
    · have hzraw : eval (target a) (raw b j) = 0 := by
        rw [heval]
        have hprod :
            (∏ a' ∈ Finset.univ.erase j, (target a - target a')) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩) (sub_self _)
        rw [hprod, zero_mul]
      rw [hzraw, mul_zero]
  · intro i' hi'
    obtain ⟨b, e, a, h⟩ := window_hits_selected (by omega) hk hn hsize i i' hi'
    refine ⟨b, a, fun j => ?_⟩
    rw [hbasis, h, heval b j (extra b e)]
    change (eval (target j) (raw b j))⁻¹ *
      ((∏ a' ∈ Finset.univ.erase j, (extra b e - target a')) *
        (∏ e', (extra b e - extra b e'))) = 0
    have hprod : (∏ e', (extra b e - extra b e')) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ _) (sub_self _)
    rw [hprod, mul_zero, mul_zero]

end Semaev
