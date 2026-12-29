import Aggregate
import Slack

/-! Combine the tests against the two fixed profiles and the fair mixture.
All coefficients in this combination are strictly positive. -/
noncomputable section
namespace Congestion
open Finset
variable {I E : Type} [Fintype I]

lemma monomial (D O : Profile I E) (e : E) (j : ℕ) (hj : j ∈ range 3) :
    0 ≤ 27945740 * atLoad O e j - 12466934 * atLoad D e j +
      8529429 * testTerm D O 0 e j + 13689031 * testTerm D O 1 e j +
      5727280 * testTerm D O (1/2) e j := by
  have z := overlap (col D e) (col O e)
  have h := slack _ _ _ z.1 z.2 j (Nat.le_of_lt_succ (mem_range.mp hj))
  simp only [testTerm,atLoad,effect]
  linarith only [h]

variable [Fintype E]
lemma add_tests (g : Game I E) (D O : Profile I E) :
    0 ≤ 27945740 * bill g (atLoad O) - 12466934 * bill g (atLoad D) +
      8529429 * bill g (testTerm D O 0) + 13689031 * bill g (testTerm D O 1) +
      5727280 * bill g (testTerm D O (1/2)) := by
  simp only [bill,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply sum_nonneg
  intro e _
  apply sum_nonneg
  intro j hj
  have h := mul_nonneg (g.nonneg e j) (monomial D O e j hj)
  simp only [mul_add,mul_sub] at h
  linarith only [h]

variable [DecidableEq I]

theorem upper (g : Game I E) (D O : Profile I E)
    (hd : Dominant g D) (ho : Legal g O) :
    6233467 * total g D ≤ 13972870 * total g O := by
  have h := add_tests g D O
  rw [← total_bill,← total_bill,← mixed_bill,← mixed_bill,← mixed_bill] at h
  linarith only [h,test_nonpos g D O hd ho 0 le_rfl zero_le_one,
    test_nonpos g D O hd ho 1 zero_le_one le_rfl,
    test_nonpos g D O hd ho (1/2) (by norm_num) (by norm_num)]

end Congestion
