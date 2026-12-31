import Count

noncomputable section
namespace AdmissionClaim
variable {m : ℕ}

/-- A legal initial reservation of duration T contains at least one of
the seven probes. This one-sided version of the partition suffices. -/
lemma marks {T : ℝ} (ht : 4 < T) (e : Entry m) (h : Fits e)
    (he : e.1.p = T ∧ e.1.d = 7*T) (hr : 0 ≤ e.1.r) :
    value e ≤ T ∧ value e ≤ T*(mark (1*T) e +
      mark (2*T) e +
      mark (3*T) e +
      mark (4*T) e +
      mark (5*T) e +
      mark (6*T) e +
      mark (7*T) e) := by
  obtain ⟨hp,hd⟩ := he
  rcases e with ⟨j,_|a⟩
  · simp only [value,mark]
    constructor <;> linarith
  change j.p = T at hp
  change j.d = 7*T at hd
  change 0 ≤ j.r at hr
  change j.r ≤ a.start ∧ a.start+j.p ≤ j.d at h
  obtain ⟨u,v⟩ := h
  change j.p ≤ T ∧ _
  refine ⟨hp.le, ?_⟩
  rw [show value (m:=m) (j,some a) = T from hp]
  apply (show T = T * 1 by ring).le.trans
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have n1 := nn (1*T) (j,some a)
  have n2 := nn (2*T) (j,some a)
  have n3 := nn (3*T) (j,some a)
  have n4 := nn (4*T) (j,some a)
  have n5 := nn (5*T) (j,some a)
  have n6 := nn (6*T) (j,some a)
  have n7 := nn (7*T) (j,some a)
  have hit (x : ℝ) (h₁ : a.start < x) (h₂ : x ≤ a.start+j.p) :
      mark x (j,some a) = 1 := ite_eq_left ⟨h₁,h₂⟩
  rcases lt_or_ge a.start (1*T) with lt|l1
  · have w := hit (1*T) lt (by linarith)
    linarith only [w,n2,n3,n4,n5,n6,n7]
  rcases lt_or_ge a.start (2*T) with lt|l2
  · have w := hit (2*T) lt (by linarith)
    linarith only [w,n1,n3,n4,n5,n6,n7]
  rcases lt_or_ge a.start (3*T) with lt|l3
  · have w := hit (3*T) lt (by linarith)
    linarith only [w,n1,n2,n4,n5,n6,n7]
  rcases lt_or_ge a.start (4*T) with lt|l4
  · have w := hit (4*T) lt (by linarith)
    linarith only [w,n1,n2,n3,n5,n6,n7]
  rcases lt_or_ge a.start (5*T) with lt|l5
  · have w := hit (5*T) lt (by linarith)
    linarith only [w,n1,n2,n3,n4,n6,n7]
  rcases lt_or_ge a.start (6*T) with lt|l6
  · have w := hit (6*T) lt (by linarith)
    linarith only [w,n1,n2,n3,n4,n5,n7]
  have w := hit (7*T) (by linarith) (by linarith)
  linarith only [w,n1,n2,n3,n4,n5,n6]

lemma totals {T : ℝ} (ht : 4 < T) (s : Schedule m)
    (h : ∀ e ∈ s, Fits e ∧ (e.1.p = T ∧ e.1.d = 7*T) ∧ 0 ≤ e.1.r) :
    load s ≤ (s.length:ℝ)*T ∧ load s ≤ T*(pop s (1*T) +
      pop s (2*T) +
      pop s (3*T) +
      pop s (4*T) +
      pop s (5*T) +
      pop s (6*T) +
      pop s (7*T)) := by
  induction s with
  | nil => simp [load,pop]
  | cons e s ih =>
    obtain ⟨hf,hp,hr⟩ := h e (by simp)
    obtain ⟨u,v⟩ := marks ht e hf hp hr
    obtain ⟨x,y⟩ := ih (fun f x => h f (List.mem_cons_of_mem _ x))
    simp only [load,pop,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one] at x y ⊢
    constructor
    · linarith only [u,x]
    · linarith only [v,y]

end AdmissionClaim
