import Reach

/-! Pay for each doubling of the path length by one surplus at that scale.
Only old jobs whose recorded slots really changed enter the bill. -/
namespace Booking
open Finset

variable {F : Offers} {a b : State} {L : ℕ}

lemma billing (ok : Feasible F a) (step : Step F a b) (hb : Feasible F b)
    (lim : b.jobs.card ≤ 2^L) :
    Shrinks F a b ∧ moves a b ≤ 2^L * L ∧
    (0 < moves a b → a.jobs.card < b.jobs.card) ∧
    (∀ k, 0 < k → k * L < moves a b → phi F a k + k ≤ phi F b k) := by
  obtain ⟨ht,i,fresh,future,h⟩ := step
  rcases h with ⟨same,loc,_⟩ | ⟨new,r,f,⟨s,S,path,_⟩,eq,short⟩
  · have sub : a.jobs ⊆ b.jobs := same.symm.subset
    have zero : moves a b = 0 := by
      rw [moves_eq loc]
      simp [changes]
    refine ⟨⟨sub,fun j hj => shrink ht hb (sub hj) (fun ne => (ne (loc j hj)).elim)⟩,?_⟩
    simp [zero]
  have sub : a.jobs ⊆ b.jobs := by rw [new]; exact subset_insert _ _
  have larger : a.jobs.card < b.jobs.card := by
    rw [new,card_insert_of_notMem fresh]
    exact Nat.lt_succ_self _
  have room := larger.trans_le lim
  have nm : moves a b = (changes a f).card := moves_eq (fun j hj => eq j (sub hj))
  obtain ⟨cnt,change,_⟩ := path.bound fresh
  have shr : Shrinks F a b := by
    refine ⟨sub,?_⟩
    intro j hj
    apply shrink ht hb (sub hj)
    rw [eq j (sub hj)]
    exact fun ne => change j (mem_filter.mpr ⟨hj,ne⟩)
  refine ⟨shr,?_,fun _ => larger,?_⟩
  · have small : moves a b ≤ a.jobs.card := card_filter_le _ _
    cases L with
    | zero => simp only [pow_zero] at room; omega
    | succ n =>
      rw [Nat.mul_succ]
      omega
  intro k pos big
  have far : Far F a i (k * L) := by
    intro l g alt
    exact big.trans_le ((nm.le.trans cnt).trans (short l g alt))
  obtain ⟨X,hx,e⟩ := attain F a k
  have inc := confined ok hx e future pos room far
  have mem : i ∈ b.jobs := by rw [new]; exact mem_insert_self _ _
  have allow : available F b i ⊆ F i := by
    intro t h
    unfold available at h
    split at h
    · rw [mem_singleton.mp h]
      exact hb.2 i mem
    · exact (mem_filter.mp h).1
  have charged := charge shr fresh mem hx e (fun _ ht => inc (allow ht))
  omega

def reserve (F : Offers) (a : State) (L : ℕ) : ℕ → ℕ
  | 0 => a.jobs.card * L
  | j+1 => reserve F a L j + phi F a (2^j) * L

lemma reserve_le (ok : Feasible F a) (L j : ℕ) :
    reserve F a L j ≤ a.jobs.card * L * (j+1) := by
  induction j with
  | zero => simp [reserve]
  | succ j ih =>
    rw [reserve,Nat.mul_succ (a.jobs.card * L) (j+1)]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right L (capacity ok _))

lemma afford (sh : Shrinks F a b) (more : 0 < moves a b → a.jobs.card < b.jobs.card)
    (long : ∀ k, 0 < k → k * L < moves a b → phi F a k + k ≤ phi F b k)
    (j : ℕ) :
    reserve F a L j + min (moves a b) (2^j * L) ≤ reserve F b L j := by
  induction j with
  | zero =>
    simp only [reserve,pow_zero,one_mul]
    by_cases h : 0 < moves a b
    · have paid := Nat.mul_le_mul_right L (more h : a.jobs.card + 1 ≤ b.jobs.card)
      rw [Nat.succ_mul] at paid
      omega
    · have := Nat.mul_le_mul_right L (card_le_card sh.1)
      omega
  | succ j ih =>
    rw [reserve,reserve,pow_succ,Nat.mul_two,Nat.add_mul]
    by_cases big : 2^j * L < moves a b
    · have paid := Nat.mul_le_mul_right L (long (2^j) (Nat.pow_pos (by decide)) big)
      rw [Nat.add_mul] at paid
      omega
    · have := Nat.mul_le_mul_right L (monotone sh (2^j))
      omega

end Booking
