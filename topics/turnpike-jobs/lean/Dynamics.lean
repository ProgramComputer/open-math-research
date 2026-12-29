import TurnpikeClaim

/-! A transition decreases the work bound, including when every test is long. -/
noncomputable section
namespace Turnpike

variable {A B D T : Jobs} {k n m r j : ℕ}

@[simp] lemma serve_zero : serve 0 = 0 := by simp [serve]
lemma serve_add (A B : Jobs) : serve (A+B) = serve A + serve B := by simp only [serve,Multiset.add_bind]
@[simp] lemma serve_one (j : ℕ) : serve {j} = mark j := by simp [serve]
@[simp] lemma wt_zero : weight 0 = 0 := by simp [weight]
lemma wt_add (A B : Jobs) : weight (A+B) = weight A + weight B := by
  simp only [weight,Multiset.card_add,Multiset.sum_add]
  omega
@[simp] lemma wt_one (j : ℕ) : weight {j} = j+1 := by simp [weight,Nat.add_comm]
@[simp] lemma wt_mark (j : ℕ) : weight (mark j) = j := by cases j <;> simp [mark]

lemma mark_card (j : ℕ) : (mark j).card ≤ 1 := by cases j <;> simp [mark]

lemma wt_serve (D : Jobs) : weight (serve D) + D.card = weight D := by
  induction D using Multiset.induction_on with
  | empty => simp
  | @cons j D ih =>
    rw [← Multiset.singleton_add,serve_add,wt_add,serve_one,wt_mark,wt_add,wt_one,
      Multiset.card_add,Multiset.card_singleton]
    omega

lemma ok_add : valid k (A+B) ↔ valid k A ∧ valid k B := by
  simp only [valid,Multiset.mem_add]
  constructor
  · intro h
    exact ⟨fun i hi => h i (Or.inl hi),fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨u,v⟩ i (h|h)
    · exact u i h
    · exact v i h

lemma ok_mark (hj : j ≤ k) : valid k (mark j) := by
  cases j with
  | zero => simp [valid,mark]
  | succ j => simp [valid,mark]; omega

lemma ok_serve (h : valid k D) : valid k (serve D) := by
  intro i hi
  obtain ⟨j,hj,ht⟩ := Multiset.mem_bind.mp hi
  exact ok_mark (h j hj).le i ht

lemma card_serve (D : Jobs) : (serve D).card ≤ D.card := by
  induction D using Multiset.induction_on with
  | empty => simp
  | @cons j D ih =>
    rw [← Multiset.singleton_add,serve_add,serve_one,Multiset.card_add,Multiset.card_add,
      Multiset.card_singleton]
    exact Nat.add_le_add (mark_card _) ih

def Possible (k r : ℕ) (T : Jobs) := valid k T ∧ weight T ≤ k*r ∧ T.card ≤ r

lemma possible_add (h : Possible k r T) : Possible k (r+1) (T+mark k) := by
  refine ⟨ok_add.mpr ⟨h.1,ok_mark le_rfl⟩,?_,?_⟩
  · rw [wt_add,wt_mark,Nat.mul_succ]
    exact Nat.add_le_add_right h.2.1 _
  · rw [Multiset.card_add]
    exact Nat.add_le_add h.2.2 (mark_card k)

lemma smaller (hm : 0 < m) (busy : 0 < n + D.card) (hd : valid k D)
    {a : Action} (ha : Legal m n D a) (ht : Possible k a.tests T) :
    valid k (serve a.working + a.waiting + T) ∧
    work k (n-a.tests) (serve a.working + a.waiting + T) < work k n D := by
  obtain ⟨le,e,full⟩ := ha
  have h := ok_add.mp (e.symm ▸ hd : valid k (a.working + a.waiting))
  refine ⟨ok_add.mpr ⟨ok_add.mpr ⟨ok_serve h.1,h.2⟩,ht.1⟩,?_⟩
  unfold work
  have eq := congrArg weight e
  rw [wt_add] at eq
  have part : (k+1) * (n - a.tests) + (k+1) * a.tests = (k+1) * n := by
    rw [← Nat.mul_add,Nat.sub_add_cancel le]
  rw [Nat.succ_mul k a.tests] at part
  rw [wt_add,wt_add]
  have := wt_serve a.working
  have := ht.2.1
  omega

end Turnpike
