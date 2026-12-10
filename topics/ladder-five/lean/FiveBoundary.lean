import FiveBoundaryData
import Mathlib.Tactic.IntervalCases

namespace Five
open Ladder
open scoped BigOperators
noncomputable section

def bound (n : ℕ) : ℝ :=
  if n < 2 then 2 else if n = 2 then 7 else if n = 3 then 13 else
    if n = 4 then 19 else if n = 5 then 26 else if n = 6 then 32 else
      if n = 7 then 37 else 108

theorem bound_of_ge (n : ℕ) (h : 8 ≤ n) : bound n = 108 := by
  unfold bound
  split_ifs <;> first | rfl | omega

theorem bound_pos (n : ℕ) : 0 < bound n := by
  by_cases h : n < 8
  · interval_cases n <;> norm_num [bound]
  · rw [bound_of_ge n (by omega)]
    norm_num

theorem bound_mono : Monotone bound := by
  intro m n h
  by_cases hn : n < 8
  · have hm : m < 8 := by omega
    interval_cases n <;> interval_cases m <;> norm_num [bound]
  · rw [bound_of_ge n (by omega)]
    by_cases hm : m < 8
    · interval_cases m <;> norm_num [bound]
    · rw [bound_of_ge m (by omega)]

private def evalInt (x : ℤ) : Co → ℤ
  | [] => 0
  | a :: p => a + x * evalInt x p

private theorem evalInt_cast (x : ℤ) (p : Co) : (evalInt x p : ℝ) = ev x p := by
  induction p with
  | nil => simp [evalInt, ev]
  | cons a p ih => simp [evalInt, ev, ih]

private def isum : {d : ℕ} → (Fin d → ℤ) → ℤ
  | 0, _ => 0
  | _+1, f => f 0 + isum (fun i => f i.succ)

private theorem isum_cast {d : ℕ} (f : Fin d → ℤ) :
    (isum f : ℝ) = ∑ i, (f i : ℝ) := by
  induction d with
  | zero => simp [isum]
  | succ d ih => rw [isum, Int.cast_add, ih, Fin.sum_univ_succ]

set_option maxRecDepth 12000 in
theorem initial108_check :
    ∀ i : Fin 21, values108 i.val = (-1 : ℤ)^i.val * evalInt 108 (initial i) := by
  decide

set_option maxRecDepth 12000 in
theorem signlag108_check :
    ∀ i : Fin 21, signedLags108 i = (-1 : ℤ)^(i.val+1) * evalInt 108 (lagCoeffs i) := by
  decide

set_option maxRecDepth 12000 in
theorem step108_check :
    ∀ n : Fin 63, values108 (n.val+21) =
       isum (fun i : Fin 21 => signedLags108 i * values108 (n.val+(20-i.val))) := by
  decide

set_option maxRecDepth 12000 in
theorem stride108_check :
    ∀ n : Fin 21, values108 (n.val+63) =
       isum (fun i : Fin 21 => strideLags108 i * values108 (n.val+(20-i.val)*3)) := by
  decide

private def growth : ℤ := 3189864

theorem growth_pos : 0 < growth := by decide

set_option maxRecDepth 12000 in
theorem values108_pos : ∀ n : Fin 66, 0 < values108 n.val := by
  decide

set_option maxRecDepth 12000 in
theorem growth108_check :
    ∀ n : Fin 63, growth * values108 n.val < values108 (n.val+3) := by
  decide

set_option maxRecDepth 12000 in
theorem posLags108_check :
    ∀ i : Fin 21, 0 < posLags108 i := by
  decide

set_option maxRecDepth 12000 in
theorem posLags108_update :
    ∀ i : Fin 20, posLags108 i.succ =
        strideLags108 i.succ + growth * posLags108 i.castSucc := by
  decide

theorem posLags108_zero : posLags108 0 = strideLags108 0 - growth := by decide

private def signed (f : ℝ → ℕ → ℝ) (x : ℝ) (n : ℕ) := (-1 : ℝ)^n * f x n

private theorem signed108_step (f : ℝ → ℕ → ℝ)
    (hf : ∀ x n, f x (n+21) = ∑ i : Fin 21, ev x (lagCoeffs i) * f x (n+(20-i.val)))
    (n : ℕ) :
    signed f 108 (n+21) =
      ∑ i : Fin 21, (signedLags108 i : ℝ) * signed f 108 (n+(20-i.val)) := by
  rw [signed, hf, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : (signedLags108 i : ℝ) = (-1 : ℝ)^(i.val+1) * ev 108 (lagCoeffs i) := by
    rw [signlag108_check]; push_cast; rw [evalInt_cast]; norm_num
  have he : i.val+1+(n+(20-i.val)) = n+21 := by omega
  rw [h, signed, ← he, pow_add]
  ring

private theorem signed108_eq (f : ℝ → ℕ → ℝ)
    (hf : ∀ x n, f x (n+21) = ∑ i : Fin 21, ev x (lagCoeffs i) * f x (n+(20-i.val)))
    (hi : ∀ x (i : Fin 21), f x i.val = ev x (initial i))
    (n : ℕ) (hn : n < 84) :
    signed f 108 n = values108 n := by
  induction n using Nat.strong_induction_on
  · rename_i n ih
    by_cases h : n < 21
    · have e := hi 108 ⟨n,h⟩
      have c := congrArg (fun v : ℤ => (v : ℝ)) (initial108_check ⟨n,h⟩)
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, evalInt_cast] at c
      norm_num at c
      exact (congrArg ((-1 : ℝ)^n * ·) e).trans c.symm
    · let m := n-21
      have he : m+21 = n := by dsimp [m]; omega
      have hm : m < 63 := by dsimp [m]; omega
      have c := congrArg (fun v : ℤ => (v : ℝ)) (step108_check ⟨m,hm⟩)
      have e := signed108_step f hf m
      simp only [isum_cast, Int.cast_mul] at c
      rw [he] at c e
      rw [e, c]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih _ (by omega) (by omega)]

set_option maxRecDepth 16000 in
private theorem stride108 (u : ℕ → ℝ)
    (hu : ∀ n, u (n+21) = ∑ i : Fin 21, (signedLags108 i : ℝ) * u (n+(20-i.val)))
    (hi : ∀ n < 84, u n = values108 n)
    (n : ℕ) :
    u (n+63) = ∑ i : Fin 21, (strideLags108 i : ℝ) * u (n+(20-i.val)*3) := by
  let v := fun n => u (n+63) - ∑ i : Fin 21, (strideLags108 i : ℝ) * u (n+(20-i.val)*3)
  have hv (m : ℕ) : v (m+21) =
      ∑ j : Fin 21, (signedLags108 j : ℝ) * v (m+(20-j.val)) := by
    have q (k : ℕ) : u (m+21+k) =
        ∑ j : Fin 21, (signedLags108 j : ℝ) * u (m+(20-j.val)+k) := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hu (m+k)
    simp only [v, q, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    refine congrArg (fun z : ℝ => (∑ j : Fin 21, (signedLags108 j : ℝ) * u (m+(20-j.val)+63)) - z) ?_
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hz (m : ℕ) : v m = 0 := by
    induction m using Nat.strong_induction_on
    · rename_i m ih
      by_cases hm : m < 21
      · have c := congrArg (fun v : ℤ => (v : ℝ)) (stride108_check ⟨m,hm⟩)
        simp only [isum_cast, Int.cast_mul] at c
        dsimp only [v]
        rw [hi _ (by omega), c, sub_eq_zero]
        apply Finset.sum_congr rfl
        intro i _
        rw [hi _ (by omega)]
      · let k := m-21
        have e : k+21 = m := by dsimp [k]; omega
        rw [← e, hv]
        exact Finset.sum_eq_zero (fun j _ => by rw [ih _ (by omega), mul_zero])
  exact sub_eq_zero.mp (hz n)

private theorem growth_step (u : ℕ → ℝ)
    (hu : ∀ n, u (n+63) =
      ∑ i : Fin 21, (strideLags108 i : ℝ) * u (n+(20-i.val)*3))
    (n : ℕ) :
    u (n+66) - (growth : ℝ)*u (n+63) =
       (∑ i : Fin 21, (posLags108 i : ℝ) *
        (u (n+(20-i.val)*3+3) - (growth : ℝ)*u (n+(20-i.val)*3))) +
       (growth : ℝ) * (posLags108 20 : ℝ) * u n := by
  have hu' : u (n+66) = ∑ i : Fin 21, (strideLags108 i : ℝ) * u (n+(20-i.val)*3+3) := by
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hu (n+3)
  rw [hu']
  simp only [mul_sub, Finset.sum_sub_distrib]
  have z := congrArg (fun v : ℤ => (v : ℝ)) posLags108_zero
  simp only [Int.cast_sub] at z
  have up (i : Fin 20) := congrArg (fun v : ℤ => (v : ℝ)) (posLags108_update i)
  simp only [Int.cast_add, Int.cast_mul] at up
  rw [Fin.sum_univ_succ (f := fun i : Fin 21 =>
         (strideLags108 i : ℝ) * u (n+(20-i.val)*3+3)),
      Fin.sum_univ_succ (f := fun i : Fin 21 =>
         (posLags108 i : ℝ) * u (n+(20-i.val)*3+3)),
      Fin.sum_univ_castSucc (f := fun i : Fin 21 =>
         (posLags108 i : ℝ) * ((growth : ℝ)*u (n+(20-i.val)*3)))]
  have sums :
      (∑ i : Fin 20, (posLags108 i.succ : ℝ) * u (n+(20-i.succ.val)*3+3)) =
        (∑ i : Fin 20, (strideLags108 i.succ : ℝ)*u (n+(20-i.succ.val)*3+3)) +
        (∑ i : Fin 20, (posLags108 i.castSucc : ℝ) *
          ((growth : ℝ)*u (n+(20-i.castSucc.val)*3))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [up]
    have e : n+(20-i.succ.val)*3+3 = n+(20-i.castSucc.val)*3 := by
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    rw [e]
    ring
  rw [sums, z]
  simp only [Fin.val_zero, Fin.val_last, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
  rw [show n+20*3+3 = n+63 by omega, show Fin.last 20 = (20 : Fin 21) by decide]
  ring

private theorem signed108_pos (u : ℕ → ℝ)
    (hu : ∀ n, u (n+63) =
      ∑ i : Fin 21, (strideLags108 i : ℝ) * u (n+(20-i.val)*3))
    (hi : ∀ n < 84, u n = values108 n) (n : ℕ) :
    0 < u n := by
  have hg : (0 : ℝ) < (growth : ℝ) := by exact_mod_cast growth_pos
  have hc (i : Fin 21) : (0 : ℝ) < (posLags108 i : ℝ) := by
    exact_mod_cast posLags108_check i
  suffices ∀ n, 0 < u n ∧ (3 ≤ n → (growth : ℝ) * u (n-3) < u n) from (this n).1
  intro n
  induction n using Nat.strong_induction_on
  · rename_i n ih
    by_cases hn : n < 66
    · refine ⟨?_, fun h3 => ?_⟩
      · rw [hi n (by omega)]
        exact_mod_cast values108_pos ⟨n,hn⟩
      · rw [hi _ (by omega), hi n (by omega)]
        have e := growth108_check ⟨n-3, by omega⟩
        change growth * values108 (n-3) < values108 (n-3+3) at e
        rw [show n-3+3=n by omega] at e
        exact_mod_cast e
    · let m := n-66
      have hm : m+66=n := by dsimp [m]; omega
      have h63 : m+63=n-3 := by omega
      have e := growth_step u hu m
      rw [hm, h63] at e
      have hsum : 0 ≤ ∑ i : Fin 21, (posLags108 i : ℝ) *
          (u (m+(20-i.val)*3+3) - (growth : ℝ)*u (m+(20-i.val)*3)) := by
        refine Finset.sum_nonneg (fun i _ => mul_nonneg (hc i).le ?_)
        have hh := (ih (m+(20-i.val)*3+3) (by omega)).2 (by omega)
        exact sub_nonneg.mpr (by simpa only [Nat.add_sub_cancel] using hh.le)
      have ht := mul_pos (mul_pos hg (hc 20)) (ih m (by omega)).1
      have he := add_pos_of_nonneg_of_pos hsum ht
      rw [← e, sub_pos] at he
      exact ⟨lt_trans (mul_pos hg (ih (n-3) (by omega)).1) he, fun _ => he⟩

/-- The signed row evaluation at the moving boundary is positive. -/
theorem boundary (f : ℝ → ℕ → ℝ)
    (hf : ∀ x n, f x (n+21) = ∑ i : Fin 21, ev x (lagCoeffs i) * f x (n+(20-i.val)))
    (hi : ∀ x (i : Fin 21), f x i.val = ev x (initial i)) (n : ℕ) :
    0 < (-1 : ℝ)^n * f (bound n) n := by
  by_cases h : n < 8
  · have hh := hi (bound n) ⟨n, by omega⟩
    change f (bound n) n = _ at hh
    rw [hh]
    interval_cases n <;> norm_num [bound, initial, ev]
  · rw [bound_of_ge n (by omega)]
    change 0 < signed f 108 n
    have c := signed108_step f hf
    have i := signed108_eq f hf hi
    exact signed108_pos (signed f 108) (stride108 _ c i) i n

end
end Five
