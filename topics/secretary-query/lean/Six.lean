import Drawing

noncomputable section
namespace Query
open scoped Classical

/-- Rank eight arrives before all six high candidates. -/
def early (t : OrderKey) : Prop := ∀ k < 6, t 7 < t k

theorem no_bit (t : OrderKey) (n : ℕ) (b : Mask) :
    signal n t 6 (push true b) = false := by
  rw [signal,decide_eq_false_iff_not]
  rintro ⟨i,_,h,_⟩
  exact Bool.noConfusion (h 0 (Nat.zero_le _))

theorem yes_bit {n : ℕ} {t : OrderKey} (hn : 9 ≤ n) (ht : early t) (b : Mask) :
    signal n t 6 (push false b) = true := by
  rw [signal,decide_eq_true_eq]
  refine ⟨0,by omega,?_,ht⟩
  intro j hj
  obtain rfl : j = 0 := by omega
  rfl

theorem late_bit {t : OrderKey} (n : ℕ) (ht : ¬ early t) (b : Mask) :
    signal n t 6 (push false (push true b)) = false := by
  rw [signal,decide_eq_false_iff_not]
  rintro ⟨i,_,h,g⟩
  by_cases hi : i = 0
  · subst i
    exact ht g
  exact Bool.noConfusion (h 1 (by omega))

theorem six_ge {n : ℕ} (hn : 9 ≤ n) (t : OrderKey) (b : Mask) :
    six (signal n t 6 b) (slot t 6 0) ≤ score policy n t 6 b := by
  simpa [mass,hn] using earned n 6 t b (by decide)

theorem six_min {n : ℕ} (hn : 9 ≤ n) (t : OrderKey) (b : Mask) :
    29/228 ≤ score policy n t 6 b := by
  refine le_trans ?_ (six_ge hn t b)
  unfold six
  split_ifs <;> norm_num

theorem six_first {n : ℕ} {t : OrderKey} (hn : 9 ≤ n)
    (hf : slot t 6 0 = 0) {b : Mask} (h : signal n t 6 b = false) :
    48/228 ≤ score policy n t 6 b := by
  simpa [six,hf,h] using six_ge hn t b

theorem avg_step {m : ℕ} {f : Mask → ℝ} {x y : ℝ}
    (a : ∀ b, x ≤ f (push true b)) (d : ∀ b, y ≤ f (push false b)) :
    p*x + q*y ≤ draw p (m+1) f := by
  rw [step]
  exact add_le_add (mul_le_mul_of_nonneg_left (avg_ge a) pp.le)
    (mul_le_mul_of_nonneg_left (avg_ge d) qp.le)

def lowSix (t : OrderKey) : ℝ :=
  if slot t 8 0 = 0 then (36+12*p)/228 else
  if slot t 8 0 = 7 ∧ early t then 48/228 else 36/228

theorem six_bound {n : ℕ} {t : OrderKey} (hn : 9 ≤ n) (ht : Function.Injective t) :
    lowSix t ≤ draw p (n-7) (score policy n t 6) := by
  have ne : n - 7 = (n-9)+1+1 := by omega
  rw [ne]
  unfold lowSix
  split
  next h =>
    have a := first_iff.mp h
    have hf := (first_iff (r := 6) (t := t)).mpr (fun k hk => a k (by omega))
    have no : ¬ early t := fun e => a 7 (by decide) (e 0 (by decide))
    have l : p*(48/228)+q*(p*(48/228)+q*(29/228)) ≤
        draw p (n-9+1+1) (score policy n t 6) := by
      rw [step]
      refine add_le_add (mul_le_mul_of_nonneg_left (avg_ge ?_) pp.le)
        (mul_le_mul_of_nonneg_left (avg_step ?_ ?_) qp.le)
      · exact fun b => six_first hn hf (no_bit t n b)
      · exact fun b => six_first hn hf (late_bit n no b)
      · exact fun b => six_min hn t _
    exact le_trans (by norm_num [p,q]) l
  next =>
    split
    next h =>
      have last := last_six ht h.1
      have l : p*(36/228)+q*(55/228) ≤
          draw p (n-9+1+1) (score policy n t 6) := by
        apply avg_step
        · intro b
          simpa [six,last,no_bit] using six_ge hn t (push true b)
        · intro b
          simpa [six,last,yes_bit hn h.2] using six_ge hn t (push false b)
      exact le_trans (by norm_num [p,q]) l
    next =>
      by_cases hf : slot t 6 0 = 0
      · have l : p*(48/228)+q*(29/228) ≤
            draw p (n-9+1+1) (score policy n t 6) :=
          avg_step (fun b => six_first hn hf (no_bit t n b)) (fun b => six_min hn t _)
        exact le_trans (by norm_num [p,q]) l
      apply avg_ge
      intro b
      refine le_trans ?_ (six_ge hn t b)
      simp only [six,hf,↓reduceIte]
      split_ifs <;> norm_num

end Query
end
