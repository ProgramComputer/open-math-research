import Load
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum

noncomputable section
namespace Congestion
open Finset

variable {I E : Type} [Fintype I]

def count (a : I → Bool) : ℕ := (univ.filter fun i => a i).card
def both (a b : I → Bool) (i : I) := a i && b i

lemma overlap (a b : I → Bool) :
    count (both a b) ≤ count a ∧ count (both a b) ≤ count b := by
  constructor <;> apply card_le_card <;> intro i hi <;> simp [both] at hi ⊢ <;> tauto

lemma bitsum (a : I → Bool) : (∑ i, bit (a i)) = (count a : ℝ) := by
  simp [count,bit]

lemma bitmul (a b : Bool) : bit a * bit b = bit (a && b) := by
  cases a <;> cases b <;> simp [bit]

def mix (D O : Profile I E) (b : I → Bool) : Profile I E :=
  fun i => if b i then D i else O i

def col (s : Profile I E) (e : E) : I → Bool := fun i => s i e

def user (a b : I → Bool) (i : I) (c : Bool) := bit (if c then a i else b i)

lemma mu_sum (a b : I → Bool) (t : ℝ) :
    ∑ i, oneAvg t (user a b i) =
      t * count a + (1-t) * count b := by
  simp only [oneAvg,user,ite_true,Bool.false_eq_true,ite_false,
    Finset.sum_add_distrib,← Finset.mul_sum,bitsum]

lemma var_sum (a b : I → Bool) (t : ℝ) :
    ∑ i, t * (1-t) * (user a b i true - user a b i false)^2 =
      t * (1-t) * ((count a : ℝ) + count b - 2 * count (both a b)) := by
  have point : ∀ i, (user a b i true - user a b i false)^2 =
      bit (a i) + bit (b i) - 2 * bit (both a b i) := by
    intro i
    unfold user both
    cases a i <;> cases b i <;> norm_num [bit]
  simp only [point,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,bitsum]

variable [DecidableEq I]

lemma seen_mix (D O : Profile I E) (i : I) (e : E) (b : I → Bool) :
    seen (mix D O b) i e = readSum (user (col D e) (col O e)) (univ.erase i) b := by
  unfold seen readSum
  congr 1
  apply sum_congr rfl
  intro k _
  unfold mix user col
  cases b k <;> rfl

lemma mu_erase (a b : I → Bool) (t : ℝ) (i : I) :
    mu t (user a b) (univ.erase i) =
      1 + (t * count a + (1-t) * count b) - oneAvg t (user a b i) := by
  rw [← mu_sum,← add_sum_erase _ _ (mem_univ i),mu]
  ring

lemma var_erase (a b : I → Bool) (t : ℝ) (i : I) :
    variance t (user a b) (univ.erase i) =
      t * (1-t) * ((count a : ℝ) + count b - 2 * count (both a b)) -
      t * (1-t) * (user a b i true - user a b i false)^2 := by
  rw [← var_sum,← add_sum_erase _ _ (mem_univ i),variance]
  ring

end Congestion
