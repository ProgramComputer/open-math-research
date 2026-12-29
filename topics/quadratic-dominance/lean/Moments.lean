import CongestionClaim
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite independent mixtures. Only a first moment and the centered
second moment of a sum are needed for quadratic latencies. -/
noncomputable section
namespace Congestion
open Finset

variable {I : Type} [Fintype I]
def prob (t : ℝ) (b : Bool) := if b then t else 1-t
def avg (t : ℝ) (f : (I → Bool) → ℝ) : ℝ :=
  ∑ b : I → Bool, (∏ k, prob t (b k)) * f b
def oneAvg (t : ℝ) (f : Bool → ℝ) := t * f true + (1-t) * f false

variable (t : ℝ)

lemma avg_prod (f : I → Bool → ℝ) :
    avg t (fun b => ∏ i, f i (b i)) = ∏ i, oneAvg t (f i) := by
  have h := Fintype.prod_sum (κ := fun _ : I => Bool) (fun i b => prob t b * f i b)
  simpa only [Fintype.sum_bool,Finset.prod_mul_distrib,prob,oneAvg,avg,
    Bool.false_eq_true,ite_false,ite_true] using h.symm

lemma avg_const (a : ℝ) : avg t (fun _ : I → Bool => a) = a := by
  have h := avg_prod t (fun (_ : I) (_ : Bool) => (1 : ℝ))
  simp [oneAvg,avg] at h
  rw [avg,← Finset.sum_mul,h,one_mul]

lemma avg_add (f g : (I → Bool) → ℝ) :
    avg t (fun b => f b + g b) = avg t f + avg t g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

lemma avg_mul (a : ℝ) (f : (I → Bool) → ℝ) :
    avg t (fun b => a * f b) = a * avg t f := by
  rw [avg,avg,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma avg_sum {J : Type} (s : Finset J) (f : J → (I → Bool) → ℝ) :
    avg t (fun b => ∑ j ∈ s, f j b) = ∑ j ∈ s, avg t (f j) := by
  simp only [avg,Finset.mul_sum]
  rw [Finset.sum_comm]

lemma avg_nonpos (h : 0 ≤ t) (h' : t ≤ 1) {f : (I → Bool) → ℝ}
    (hf : ∀ b, f b ≤ 0) : avg t f ≤ 0 := by
  apply sum_nonpos
  intro b _
  apply mul_nonpos_of_nonneg_of_nonpos _ (hf b)
  apply prod_nonneg
  intro i _
  unfold prob
  split
  · exact h
  · exact sub_nonneg.mpr h'

variable [DecidableEq I]
def atBit (i : I) (f : Bool → ℝ) (k : I) (a : Bool) := if k=i then f a else 1

lemma bitprod (i : I) (f : Bool → ℝ) (b : I → Bool) :
    ∏ k, atBit i f k (b k) = f (b i) :=
  Fintype.prod_ite_eq' i (fun k => f (b k))

lemma bitavg (i : I) (f : Bool → ℝ) :
    ∏ k, oneAvg t (atBit i f k) = oneAvg t f := by
  have eq : ∀ k, oneAvg t (atBit i f k) = if k=i then oneAvg t f else 1 := by
    intro k
    by_cases e : k=i <;> simp [e,oneAvg,atBit]
  simp only [eq]
  exact Fintype.prod_ite_eq' i (fun _ => oneAvg t f)

lemma avg_one (i : I) (f : Bool → ℝ) :
    avg t (fun b => f (b i)) = oneAvg t f := by
  simpa only [bitprod,bitavg] using avg_prod t (atBit i f)

lemma avg_two {i j : I} (h : i ≠ j) (f g : Bool → ℝ) :
    avg t (fun b => f (b i) * g (b j)) = oneAvg t f * oneAvg t g := by
  have eq : ∀ k, oneAvg t (fun a => atBit i f k a * atBit j g k a) =
      oneAvg t (atBit i f k) * oneAvg t (atBit j g k) := by
    intro k
    by_cases e : k=i
    · subst k
      simp [oneAvg,atBit,h]
    · simp [oneAvg,atBit,e]
  simpa only [eq,Finset.prod_mul_distrib,bitprod,bitavg] using
    avg_prod t (fun k a => atBit i f k a * atBit j g k a)

end Congestion
