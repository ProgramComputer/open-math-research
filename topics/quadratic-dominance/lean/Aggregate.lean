import Tests

/-! Reorder the finite sums over players, resources and the three
monomials. The same identities evaluate the symmetric example. -/
noncomputable section
namespace Congestion
open Finset

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]

def bill (g : Game I E) (f : E → ℕ → ℝ) :=
  ∑ e, ∑ j ∈ range 3, g.coeff e j * f e j

def atLoad (D : Profile I E) (e : E) (j : ℕ) :=
  (count (col D e) : ℝ)^(j+1)

def testTerm (D O : Profile I E) (t : ℝ) (e : E) (j : ℕ) :=
  effect (count (col D e)) (count (col O e)) (count (both (col D e) (col O e))) j t

omit [DecidableEq I] in
lemma collect (g : Game I E) (v : I → E → ℕ → ℝ) :
    ∑ i, bill g (v i) = bill g (fun e j => ∑ i, v i e j) := by
  unfold bill
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

lemma cost_bill (g : Game I E) (i : I) (a : Action E) (s : Profile I E) :
    cost g i a s = bill g (fun e j => bit (a e) * seen s i e ^ j) := by
  unfold cost bill
  apply sum_congr rfl
  intro e _
  rw [Finset.mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma total_bill (g : Game I E) (D : Profile I E) : total g D = bill g (atLoad D) := by
  simp only [total,cost_bill]
  rw [collect g (fun i e j => bit (D i e) * seen D i e ^ j)]
  apply congrArg (bill g)
  funext e j
  have term : ∀ i, bit (D i e) * seen D i e ^ j =
      bit (col D e i) * (count (col D e) : ℝ)^j := by
    intro i
    by_cases h : D i e = true
    · have eq : seen D i e = count (col D e) := by
        rw [← bitsum,← add_sum_erase _ _ (mem_univ i)]
        simp only [col,h,bit,ite_true,seen]
        rfl
      rw [eq]
      rfl
    · simp [bit,h,col]
  simp only [term,← Finset.sum_mul,bitsum,atLoad,pow_succ']

lemma diff_bill (g : Game I E) (D O : Profile I E) (i : I) (b : I → Bool) :
    diff g D O i b = bill g (fun e j =>
      (bit (D i e)-bit (O i e))*readSum (user (col D e) (col O e)) (univ.erase i) b ^ j) := by
  simp only [diff,cost_bill,bill,seen_mix,sub_mul,mul_sub,Finset.sum_sub_distrib]

lemma avg_bill (g : Game I E) (v : (I → Bool) → E → ℕ → ℝ) (t : ℝ) :
    avg t (fun b => bill g (v b)) = bill g (fun e j => avg t fun b => v b e j) := by
  simp only [bill]
  rw [avg_sum t univ (fun e b => ∑ j ∈ range 3, g.coeff e j * v b e j)]
  apply sum_congr rfl
  intro e _
  rw [avg_sum t (range 3) (fun j b => g.coeff e j * v b e j)]
  simp only [avg_mul]

lemma mixed_bill (g : Game I E) (D O : Profile I E) (t : ℝ) :
    avg t (fun b => ∑ i, diff g D O i b) = bill g (testTerm D O t) := by
  let v := fun (b : I → Bool) i e (j : ℕ) =>
    (bit (D i e)-bit (O i e))*readSum (user (col D e) (col O e)) (univ.erase i) b ^ j
  have a : ∀ b, ∑ i, diff g D O i b = bill g (fun e j => ∑ i, v b i e j) := by
    intro b
    simp only [diff_bill]
    exact collect g (v b)
  simp only [a]
  rw [avg_bill g (fun b e j => ∑ i, v b i e j)]
  unfold bill
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro j hj
  have h : j ≤ 2 := by have := mem_range.mp hj; omega
  change g.coeff e j * avg t (fun b => ∑ i, v b i e j) = _
  rw [avg_sum t univ (fun i b => v b i e j)]
  simp only [v,avg_mul]
  exact congrArg (fun x => g.coeff e j * x) (resource_test (col D e) (col O e) j h t)

end Congestion
