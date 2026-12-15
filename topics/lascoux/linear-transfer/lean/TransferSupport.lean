import TransferOrder
import TransferActions

namespace Transfer

variable {K : Type} [CommSemiring K]

@[simp] theorem shift_zero : shift (0 : Row K) = 0 := rfl
theorem shift_add (a b : Row K) : shift (a+b) = shift a + shift b := rfl
theorem shift_wt (x : K) (a : Row K) : shift (wt x a) = wt x (shift a) := rfl
theorem wt_add (x : K) (a b : Row K) : wt x (a+b) = wt x a + wt x b := by
  funext i; simp [wt,mul_add]

theorem empty_factor (F : Forms K) (σ : Color) : coeff ([]::F) σ = 0 := by
  rw [coeff_cons]; rfl

theorem coeff_nil (σ : Color) :
    coeff ([] : Forms K) σ = fun i => if i = 0 then 1 else 0 := by
  funext i; simp [coeff,expand,word]

def Missing (F : Forms K) (j : ℕ) : Prop :=
  ∀ L ∈ F, ∀ t ∈ L, t.2 ≠ j

theorem missing_pin {F : Forms K} {j : ℕ} (h : Missing F j) (σ : Color) (v : Mode) :
    coeff F (pin σ j v) = coeff F σ := by
  induction F generalizing σ with
  | nil => rw [coeff_nil,coeff_nil]
  | cons L F ih =>
    have hf : Missing F j := fun l hl => h l (List.mem_cons_of_mem _ hl)
    have hl : ∀ t ∈ L, t.2 ≠ j := h L (by simp)
    clear h
    induction L with
    | nil => simp [empty_factor]
    | cons t l step =>
      obtain ⟨c,k⟩ := t
      have hk : k ≠ j := hl (c,k) (by simp)
      rw [split_term,split_term,step (fun t ht => hl t (List.mem_cons_of_mem _ ht))]
      cases e : σ k <;>
        simp [act,pin_other σ hk,e,ih hf,pin_comm σ (Ne.symm hk)]

def cost {R : Type} : Forms R → ℕ
  | [] => 0
  | L::F => L.length + 1 + cost F

omit [CommSemiring K] in
theorem cost_perm {F G : Forms K} (h : F.Perm G) : cost F = cost G := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [cost,ih]
  | swap _ _ _ => simp only [cost]; omega
  | trans _ _ e g => exact e.trans g

theorem expose {F : Forms K} {j : ℕ} (h : ¬ Missing F j) :
    ∃ (c : K) (L : Form K) (G : Forms K),
    coeff F = coeff (((c,j)::L)::G) ∧ cost F = cost (((c,j)::L)::G) := by
  classical
  unfold Missing at h
  push Not at h
  obtain ⟨M,hM,⟨c,k⟩,ht,hk⟩ := h
  change k = j at hk
  subst k
  have f := List.perm_cons_erase hM
  have g := List.perm_cons_erase ht
  exact ⟨c,_,_,(coeff_perm f).trans (form_perm g _),
    (cost_perm f).trans (by simp only [cost,g.length_eq])⟩

variable [LinearOrder K] [IsStrictOrderedRing K] [CanonicallyOrderedAdd K]

theorem word_live (s : List ℕ) (σ : Color) : Live (word (K := K) s σ) := by
  induction s with
  | nil => exact ⟨0, by simp [word]⟩
  | cons j w ih =>
    cases e : σ j with
    | low => simpa [word,e] using ih
    | high => simpa [word,e] using ih.step
    | free => rw [word,e]; exact ih.add_left _

theorem collect_live (s : List (K × List ℕ)) (σ τ : Color) (h : ¬ Live (collect s σ)) :
    collect s τ = 0 := by
  induction s with
  | nil => funext i; simp [collect]
  | cons a s ih =>
    obtain ⟨c,w⟩ := a
    have eqn (ρ : Color) : collect ((c,w)::s) ρ = wt c (word w ρ) + collect s ρ := by
      funext i; simp [collect,wt]
    rw [eqn] at h ⊢
    have hc : c = 0 := by
      by_contra hc
      have pos : 0 < c := lt_of_le_of_ne zero_le (Ne.symm hc)
      exact h (((word_live w σ).wt pos).add_left _)
    have hs := ih (fun hg => h (hg.add_right _))
    funext i; simp [hs,hc,wt]

theorem inactive {F : Forms K} {σ : Color} (h : ¬ Live (coeff F σ)) (τ : Color) :
    coeff F τ = 0 := collect_live (expand F) σ τ h

theorem inactive_cons {F : Forms K} {σ : Color} (h : ¬ Live (coeff F σ)) (L : Form K) :
    coeff (L::F) σ = 0 := by
  have he : coeff F = 0 := funext (inactive h)
  rw [coeff_cons,he,apply_zero]; rfl

end Transfer
