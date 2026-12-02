import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset

def cycleConv (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), a i*b (n-i)

def cycleShift (u v : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  u*a n-v*a (n+1)

def cycleRestrict (k : ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if k ≤ n then a n else 0

def cycleAtom (j : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  if n=j then x else 0

theorem cycle_conv_shift (a b : ℕ → ℝ) (hb : b 0=0) (u v : ℝ) (n : ℕ) :
    cycleShift u v (cycleConv a b) n = cycleConv a (cycleShift u v b) n := by
  simp only [cycleShift,cycleConv]
  rw [sum_range_succ _ (n+1),Nat.sub_self,hb,mul_zero,add_zero,mul_sum,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have he : n+1-i=n-i+1 := by have := mem_range.mp hi; omega
  rw [he]
  ring

theorem cycle_conv_zero (a b : ℕ → ℝ) (hb : b 0=0) : cycleConv a b 0=0 := by
  simp [cycleConv,hb]

theorem cycle_conv_sub (a b c : ℕ → ℝ) (n : ℕ) :
    cycleConv a (fun j => b j-c j) n = cycleConv a b n-cycleConv a c n := by
  simp only [cycleConv,mul_sub,sum_sub_distrib]

theorem cycle_conv_atom (a : ℕ → ℝ) (j n : ℕ) (x : ℝ) :
    cycleConv a (cycleAtom j x) n = if j ≤ n then a (n-j)*x else 0 := by
  unfold cycleConv cycleAtom
  by_cases h : j ≤ n
  · rw [if_pos h]
    calc
      _ = a (n-j)*(if n-(n-j)=j then x else 0) := by
        apply sum_eq_single (n-j)
        · intro i hi hne
          have := mem_range.mp hi
          rw [if_neg (by omega : n-i ≠ j),mul_zero]
        · intro hn
          exact (hn (mem_range.mpr (by omega))).elim
      _ = _ := by rw [if_pos (by omega)]
  · rw [if_neg h]
    apply sum_eq_zero
    intro i _
    rw [if_neg (by omega : n-i ≠ j),mul_zero]

theorem cycle_shift_restrict {k : ℕ} (hk : 0<k) (a : ℕ → ℝ) (u v : ℝ) (n : ℕ) :
    cycleShift u v (cycleRestrict k a) n =
      cycleRestrict k (cycleShift u v a) n-cycleAtom (k-1) (v*a k) n := by
  by_cases hi : k ≤ n
  · simp [cycleShift,cycleRestrict,cycleAtom,hi,show k≤n+1 by omega,show n ≠ k-1 by omega]
  · by_cases he : n+1=k
    · simp only [cycleShift,cycleRestrict,cycleAtom,if_neg hi,if_pos (show k ≤ n+1 by omega),
        if_pos (show n=k-1 by omega),he,mul_zero]
    · simp [cycleShift,cycleRestrict,cycleAtom,hi,show ¬k≤n+1 by omega,show n ≠ k-1 by omega]

#print axioms cycle_conv_shift
#print axioms cycle_conv_atom
#print axioms cycle_shift_restrict
end OpenMathResearch.LongCycleExcedances
