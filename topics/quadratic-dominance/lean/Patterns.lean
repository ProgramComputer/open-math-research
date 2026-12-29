import Orbit
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Four disjoint load patterns. The factorial-sized resource set is
handled by bijections. Only sums with four terms require arithmetic. -/
noncomputable section
namespace Congestion
open Finset

variable {I K : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
lemma count_permute (a : I → Bool) (π : Equiv.Perm I) :
    count (fun i => a (π i)) = count a := by
  have h := Fintype.sum_equiv π (fun i => bit (a (π i))) (fun i => bit (a i)) (fun i => rfl)
  rw [bitsum (fun i => a (π i)),bitsum] at h
  exact_mod_cast h

lemma orbit_bill [Fintype K] (a b : K → I → Bool) (W : K → ℝ) (hw : ∀ k, 0 ≤ W k)
    (f : Resource I K → ℕ → ℝ) (v : K → ℝ)
    (h : ∀ k π, f (k,π) 2 = v k) :
    bill (game a b W hw) f =
      (Fintype.card (Equiv.Perm I) : ℝ) * ∑ k, W k * v k := by
  unfold bill
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [game,sum_range_succ,sum_range_zero,show (0:ℕ) ≠ 2 by decide,
    show (1:ℕ) ≠ 2 by decide,ite_true,ite_false,zero_mul,zero_add,h,
    sum_const,card_univ,nsmul_eq_mul]

namespace Example
abbrev P := Fin 326
abbrev T := Fin 4
def x : T → P
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 239

def y : T → P
  | 3 => 87
  | _ => 1

def W : T → ℝ
  | 0 => 19794732
  | 1 => 1481899
  | 2 => 1681728
  | 3 => 3

lemma hw : ∀ k, 0 ≤ W k := by
  intro k
  fin_cases k <;> norm_num [W]

def low (r : P) (i : P) := decide (i < r)
def a (k : T) (i : P) := low (x k) i
def b (k : T) (i : P) := low (y k) i.rev
def G := game a b W hw
def D := orbit a
def O := orbit b
def size : ℝ := Fintype.card (Equiv.Perm P)

lemma low_count (r : P) : count (low r) = r.val := by
  have h : univ.filter (fun i => low r i = true) = Iio r := by
    ext i
    simp [low]
  rw [count,h,Fin.card_Iio]

lemma a_count (k : T) : count (a k) = (x k).val := low_count _
lemma b_count (k : T) : count (b k) = (y k).val :=
  (count_permute (low (y k)) Fin.revPerm).trans (low_count _)

lemma separate (k : T) (i : P) : both (a k) (b k) i = false := by
  have h : (x k).val + (y k).val ≤ 326 := by fin_cases k <;> decide
  by_cases hi : i < x k
  · change i.val < (x k).val at hi
    have hi' : i.rev ≥ y k := by rw [ge_iff_le,Fin.le_def,Fin.val_rev]; omega
    simp [both,a,b,low,not_lt.mpr hi']
  · simp [both,a,low,hi]

lemma costs : total G D = size * 55891480 ∧ total G O = size * 24933868 := by
  have eq (c : T → P → Bool) :
      total G (orbit c) = size * ∑ k, W k * (count (c k) : ℝ)^3 := by
    rw [total_bill]
    apply orbit_bill
    intro k π
    exact congrArg (fun n : ℕ => (n : ℝ)^3) (count_permute (c k) π)
  unfold D O
  rw [eq,eq]
  constructor
  · apply congrArg (size * ·)
    simp only [a_count,Fin.sum_univ_succ]
    norm_num [x,W]
  · apply congrArg (size * ·)
    simp only [b_count,Fin.sum_univ_succ]
    norm_num [y,W]

lemma balance (t : ℝ) : bill G (testTerm D O t) = 0 := by
  have eq : bill G (testTerm D O t) = size * ∑ k, W k * effect (x k).val (y k).val 0 2 t := by
    apply orbit_bill
    intro k π
    have hz : count (both (col D (k,π)) (col O (k,π))) = 0 := by
      have z : both (col D (k,π)) (col O (k,π)) = fun _ => false := by
        funext i
        exact separate k (π i)
      simp [z,count]
    have ha : count (col D (k,π)) = (x k).val := (count_permute (a k) π).trans (a_count k)
    have hb : count (col O (k,π)) = (y k).val := (count_permute (b k) π).trans (b_count k)
    rw [testTerm,hz,ha,hb]
  rw [eq]
  apply mul_eq_zero.mpr
  right
  simp only [Fin.sum_univ_succ]
  norm_num [effect,«first»,lastDiff,curve,x,y,W]
  ring

end Example
end Congestion
