import Moments
noncomputable section
namespace Congestion
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]
variable (t : ℝ) (f : I → Bool → ℝ)

def readSum (s : Finset I) (b : I → Bool) :=
  1 + ∑ i ∈ s, f i (b i)

def mu (s : Finset I) :=
  1 + ∑ i ∈ s, oneAvg t (f i)

def variance (s : Finset I) :=
  ∑ i ∈ s, t * (1-t) * (f i true - f i false)^2

lemma mean_value (s : Finset I) :
    avg t (readSum f s) = mu t f s := by
  unfold readSum mu
  rw [avg_add,avg_const,avg_sum t s (fun i b => f i (b i))]
  simp only [avg_one]

lemma cross {i : I} {s : Finset I} (hi : i ∉ s) :
    avg t (fun b => f i (b i) * readSum f s b) = oneAvg t (f i) * mu t f s := by
  simp only [readSum,mu,mul_add,mul_one,Finset.mul_sum]
  rw [avg_add,avg_one,avg_sum t s (fun j b => f i (b i) * f j (b j))]
  congr 1
  exact sum_congr rfl fun j hj => avg_two t (by rintro rfl; exact hi hj) _ _

lemma second_value (s : Finset I) :
    avg t (fun b => readSum f s b ^ 2) = mu t f s ^ 2 + variance t f s := by
  induction s using Finset.induction_on with
  | empty => simp only [readSum,mu,variance,sum_empty,add_zero,one_pow,avg_const]
  | @insert i s hi ih =>
    have point : ∀ b, readSum f (insert i s) b ^ 2 =
        (fun a => f i a ^ 2) (b i) + 2 * (f i (b i) * readSum f s b) + readSum f s b ^ 2 := by
      intro b
      rw [readSum,sum_insert hi,readSum]
      ring
    simp only [point]
    rw [avg_add,avg_add,avg_mul,cross t f hi,ih,avg_one t i (fun a => f i a ^ 2)]
    simp only [mu,variance,sum_insert hi,oneAvg]
    ring
end Congestion
