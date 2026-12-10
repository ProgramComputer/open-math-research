import BoxResultant

namespace BoxShift.Semaev
noncomputable section
open Finset
variable {A B : ℤ} {D m : ℕ}

theorem rows_zero (A B : ℤ) (σ : ℕ → ℕ) (r : ℕ) (g : Bi)
    (h : ∀ x t, x ≤ 2*r → t ≤ 2*r → g x t = 0) : rows A B σ r g = 0 := by
  induction r generalizing g with
  | zero => exact h 0 0 le_rfl le_rfl
  | succ r ih =>
    rw [rows]
    apply ih
    intro x t hx ht
    simp only [entry,h x t (by omega) (by omega), h (x+2) t (by omega) (by omega),
      h (x+1) (t+1) (by omega) (by omega), h x (t+2) (by omega) (by omega),
      h (x+2) (t+1) (by omega) (by omega), h (x+1) (t+2) (by omega) (by omega),
      h (x+1) t (by omega) (by omega), h x (t+1) (by omega) (by omega),
      h (x+2) (t+2) (by omega) (by omega)]
    simp

theorem rows_lower (A B : ℤ) (σ : ℕ → ℕ) (r : ℕ) (g : Bi)
    (h : ∃ i < r, σ i < i) : rows A B σ r g = 0 := by
  induction r generalizing g with
  | zero => simp at h
  | succ r ih =>
    obtain ⟨i,hi,he⟩ := h
    rw [rows]
    by_cases e : i = r
    · subst i
      apply rows_zero
      intros
      simp [entry, show σ r ≠ r by omega,show σ r ≠ r+1 by omega,show σ r ≠ r+2 by omega]
    · exact ih _ ⟨i,by omega,he⟩

theorem rows_top (A B : ℤ) (σ : ℕ → ℕ) (r : ℕ) (g : Bi)
    (hs : ∀ i < r, σ i = i)
    (h : ∀ x t, x < 2*r → t ≤ 2*r → g x t = 0) : rows A B σ r g = g (2*r) 0 := by
  induction r generalizing g with
  | zero => rfl
  | succ r ih =>
    rw [rows, ih _ (fun i hi => hs i (by omega)) ?_]
    · simp only [entry,hs r (by omega), if_true,h (2*r+1) 1 (by omega) (by omega),
        h (2*r) 2 (by omega) (by omega), zero_add, mul_zero, sub_zero, add_zero,
        show 2*r+2 = 2*(r+1) by omega]
    · intro x t hx ht
      simp only [entry,hs r (by omega), if_true, h (x+2) t (by omega) (by omega),
        h (x+1) (t+1) (by omega) (by omega), h x (t+2) (by omega) (by omega)]
      ring

theorem nonid_drop {σ : Perm D} (ne : σ ≠ 1) :
    ∃ i : Fin (D+2), (σ i).val < i.val := by
  by_contra! h
  have eq := Equiv.sum_comp σ (fun i : Fin (D+2) => i.val)
  apply ne
  ext i
  by_contra hne
  have lt := Finset.sum_lt_sum (s := univ) (f := fun i : Fin (D+2) => i.val)
    (g := fun i => (σ i).val) (fun i _ => h i) ⟨i, mem_univ _, by
      change (σ i).val ≠ i.val at hne
      exact lt_of_le_of_ne (h i) (Ne.symm hne)⟩
  exact (ne_of_lt lt) eq.symm

theorem res_top (A B : ℤ) (D : ℕ) (g : Bi)
    (h : ∀ x t, x < 2*D → t ≤ 2*D → g x t = 0) :
    resultant A B D 0 0 g = g (2*D) 0 := by
  rw [resultant, Finset.sum_eq_single 1]
  · have hc (i : ℕ) (hi : i < D+2) : col (1 : Perm D) i = i := by simp [col,hi]
    simp only [Equiv.Perm.sign_one, Units.val_one, one_mul, block,
      zero_add,hc D (by omega),hc (D+1) (by omega),Nat.zero_le, and_self, if_true]
    exact rows_top _ _ _ _ _ (fun i hi => hc i (by omega)) h
  · intro σ _ ne
    unfold block
    split
    · rename_i he
      obtain ⟨i,hi⟩ := nonid_drop ne
      have lt : col σ i.val < i.val := by simpa [col] using hi
      have : i.val < D := by
        have := i.isLt
        by_cases h1 : i.val = D
        · rw [h1] at lt; omega
        by_cases h2 : i.val = D+1
        · rw [h2] at lt; omega
        omega
      rw [rows_lower _ _ _ _ _ ⟨i.val,this,lt⟩, mul_zero]
    · exact mul_zero _
  · simp
end
end BoxShift.Semaev

namespace BoxShift.Semaev
open Finset
noncomputable section
variable {m D : ℕ}

def IsCornerTest (D : ℕ) (F : Test m) : Prop :=
  ∀ e t, (∀ i, e i ≤ D) → t ≤ D → e ≠ (fun _ => D) → F e t = 0

theorem combine_zero (A B : ℤ) {F : Test (m+1)} (h : IsCornerTest (2*D) F)
    {e f : Exp m} (he : ∀ i, e i ≤ D) (hf : ∀ i, f i ≤ D)
    (hs : e ≠ (fun _ => D) ∨ f ≠ (fun _ => D)) (i j : ℕ) :
    combine A B D F e i f j = 0 := by
  unfold combine resultant
  apply sum_eq_zero
  intro σ _
  unfold block
  split
  · apply mul_eq_zero_of_right
    apply rows_zero
    intro x t hx ht
    refine h _ _ ?_ ht ?_
    · intro l
      cases l using Fin.cases with
      | zero => simpa using hx
      | succ l =>
        rw [Fin.cons_succ]
        have := he l
        have := hf l
        omega
    · intro eq
      have both (l : Fin m) : e l = D ∧ f l = D := by
        have u := congrFun eq l.succ
        simp only [Fin.cons_succ] at u
        have := he l
        have := hf l
        omega
      exact hs.elim (fun ne => ne (funext fun l => (both l).1))
        (fun ne => ne (funext fun l => (both l).2))
  · exact mul_zero _

theorem fold_top (A B : ℤ) (m : ℕ) (hm : 1 ≤ m) (F : Test m)
    (h : IsCornerTest (2^(m-1)) F) :
    fold A B m F = F (fun _ => 2^(m-1)) 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [fold, h (fun _ => 0) 1 (by intro; decide) (by decide) (by
        intro he; have := congrFun he 0; simp at this),sub_zero]
      rfl
    | succ m =>
      have recStep := ih (by omega)
      simp only [Nat.add_sub_cancel] at h recStep ⊢
      rw [pow_succ, Nat.mul_comm (2^m)] at h ⊢
      rw [fold,recStep]
      · rw [recStep]
        · unfold combine
          rw [res_top]
          · congr 2
            funext i
            cases i using Fin.cases <;> simp <;> omega
          · intro x t hx ht
            refine h _ _ ?_ ht ?_
            · intro i
              cases i using Fin.cases <;> simp <;> omega
            · intro he
              have := congrFun he 0
              simp only [Fin.cons_zero] at this
              omega
        · intro f j hf _ hn
          exact combine_zero A B h (fun _ => le_rfl) hf (.inr hn) _ _
      · intro e i he _ hn
        dsimp only
        rw [recStep]
        · exact combine_zero A B h he (fun _ => le_rfl) (.inl hn) _ _
        · intro f j hf _ _
          exact combine_zero A B h he hf (.inl hn) _ _

theorem leading (A B c : ℤ) (hm : 1 ≤ m) :
    coefficient A B c (fun _ : Fin m => 2^(m-1)) = 1 := by
  rw [coefficient,fold_top A B m hm]
  · simp
  · intro e t _ _ hn
    exact if_neg hn

theorem supported (A B c : ℤ) (hm : 1 ≤ m) (e : Exp m)
    (he : coefficient A B c e ≠ 0) : ∀ i, e i ≤ 2^(m-1) := by
  intro i
  by_contra hi
  apply he
  rw [coefficient,fold_top A B m hm]
  · apply if_neg
    intro eq
    exact hi (le_of_eq (congrFun eq i).symm)
  · intro f t hf _ _
    apply if_neg
    rintro rfl
    exact hi (hf i)

end
end BoxShift.Semaev
