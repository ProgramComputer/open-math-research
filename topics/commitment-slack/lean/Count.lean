import Start
import Mathlib.Data.Fintype.Card

noncomputable section
open scoped Classical
namespace AdmissionClaim
variable {m : ℕ}

/-- Occupancy immediately to the left of y. The endpoint convention matters. -/
def mark (y : ℝ) (e : Entry m) : ℝ :=
  match e.2 with
  | none => 0
  | some a => if a.start < y ∧ y ≤ a.start + e.1.p then 1 else 0

def pop (s : Schedule m) (y : ℝ) : ℝ := (s.map (mark y)).sum

lemma nn (y : ℝ) (e : Entry m) : 0 ≤ mark y e := by
  rcases e with ⟨j,_|a⟩
  · exact le_refl _
  · simp only [mark]
    split <;> norm_num

lemma pop_mono (A : Algorithm m) (xs ys : List Job) (h : Stream (xs ++ ys)) (b : ℝ) :
    pop (A.run xs) b ≤ pop (A.run (xs ++ ys)) b := by
  obtain ⟨t,ht⟩ := A.committed _ _ h.1
  rw [ht]
  simp only [pop,List.map_append,List.sum_append,le_add_iff_nonneg_right]
  suffices ∀ v : Schedule m, 0 ≤ pop v b from this t
  intro v
  induction v with
  | nil => simp [pop]
  | cons e v ih => exact add_nonneg (nn b e) ih

/-- A live job excludes its machine from the remaining live jobs. -/
lemma cap_aux (y : ℝ) (s : Schedule m) (h : s.Pairwise Compatible)
    (F : Finset (Fin m)) (hs : ∀ j a, (j,some a) ∈ s →
      a.start < y → y ≤ a.start+j.p → a.machine ∈ F) :
    pop s y ≤ F.card := by
  induction s generalizing F with
  | nil => simp [pop]
  | cons e s ih =>
    obtain ⟨w, t⟩ := List.pairwise_cons.mp h
    have ht := ih t F (fun j a he => hs j a (List.mem_cons_of_mem _ he))
    change mark y e + pop s y ≤ _
    rcases e with ⟨j,_|a⟩
    · simpa only [mark, zero_add] using ht
    by_cases v : a.start < y ∧ y ≤ a.start+j.p
    · have ha := hs j a (by simp) v.1 v.2
      have hd : (F.erase a.machine).card + 1 = F.card := Finset.card_erase_add_one ha
      have bound := ih t (F.erase a.machine) (by
        intro i b hb x z
        refine Finset.mem_erase.mpr ⟨?_,hs i b (List.mem_cons_of_mem _ hb) x z⟩
        intro eq
        have hx : a.machine = b.machine → a.start+j.p ≤ b.start ∨ b.start+i.p ≤ a.start :=
          w (i,some b) hb
        rcases hx eq.symm with hw|hw <;> linarith [v.1,v.2])
      simp only [mark,ite_eq_left v]
      rw [← hd,Nat.cast_add,Nat.cast_one,add_comm (1:ℝ)]
      exact add_le_add_left bound _
    · simpa only [mark,ite_eq_right v,zero_add] using ht

lemma cap (y : ℝ) {xs : List Job} {s : Schedule m} (h : Feasible xs s) :
    pop s y ≤ (m : ℝ) := by
  simpa using cap_aux y s h.2.2 Finset.univ (by simp)

/-- Finite schedules keep every current mark when y moves slightly left. -/
lemma move (s : Schedule m) {l y : ℝ} (hy : l < y) :
    ∃ x, l < x ∧ x < y ∧ pop s y ≤ pop s x := by
  induction s generalizing l with
  | nil => exact ⟨(l+y)/2, by linarith, by linarith, le_rfl⟩
  | cons e s ih =>
    by_cases h : mark y e = 0
    · obtain ⟨x,hx,u,v⟩ := ih hy
      exact ⟨x,hx,u,add_le_add (h.le.trans (nn x e)) v⟩
    rcases e with ⟨j,_|a⟩
    · exact (h rfl).elim
    have v : a.start < y ∧ y ≤ a.start+j.p := by
      by_contra nv
      exact h (ite_eq_right nv)
    obtain ⟨x,hx,u,w⟩ := ih (max_lt hy v.1)
    have hx' := max_lt_iff.mp hx
    have v' : a.start < x ∧ x ≤ a.start+j.p := ⟨hx'.2,u.le.trans v.2⟩
    refine ⟨x,hx'.1,u,add_le_add ?_ w⟩
    simp [mark,v,v']

end AdmissionClaim
