import Dynamics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Turnpike

def Prob (p : ℝ) := 0 ≤ p ∧ p ≤ 1

variable {p : ℝ} {k m n t : ℕ} {D : Jobs} {V W : Value}

lemma batch_le (hp : Prob p) (r : ℕ) {f g : Jobs → ℝ}
    (h : ∀ T, Possible k r T → f T ≤ g T) : batch p k r f ≤ batch p k r g := by
  induction r generalizing f g with
  | zero => exact h 0 (by simp [Possible,valid])
  | succ r ih =>
    simp only [batch]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ hp.1
      apply ih
      exact fun T hT => h T ⟨hT.1,hT.2.1.trans (Nat.mul_le_mul_left k (Nat.le_succ r)),
        hT.2.2.trans (Nat.le_succ r)⟩
    · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hp.2)
      apply ih
      exact fun T hT => h _ (possible_add hT)

lemma batch_const (p c : ℝ) (k r : ℕ) : batch p k r (fun _ => c) = c := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [batch,ih]; ring

lemma batch_pair (p u v : ℝ) (k r : ℕ) (f g : Jobs → ℝ) :
    batch p k r (fun T => u*f T + v*g T) = u*batch p k r f + v*batch p k r g := by
  induction r generalizing f g with
  | zero => rfl
  | succ r ih =>
    simp only [batch]
    rw [ih f g,ih (fun T => f (T + mark k)) (fun T => g (T + mark k))]
    ring

lemma after_le (hp : Prob p) (hm : 0 < m) (busy : 0 < n+D.card)
    (hd : valid k D) {a : Action} (ha : Legal m n D a)
    (h : ∀ b R, valid k R → work k b R < work k n D → V b R ≤ W b R) :
    after p k V n a ≤ after p k W n a := by
  unfold after
  apply batch_le hp
  intro T ht
  obtain ⟨hv,lt⟩ := smaller hm busy hd ha ht
  exact h _ _ hv lt

lemma after_eq (hp : Prob p) (hm : 0 < m) (busy : 0 < n+D.card)
    (hd : valid k D) {a : Action} (ha : Legal m n D a)
    (h : ∀ b R, valid k R → work k b R < work k n D → V b R = W b R) :
    after p k V n a = after p k W n a :=
  le_antisymm (after_le hp hm busy hd ha (fun b R v l => (h b R v l).le))
    (after_le hp hm busy hd ha (fun b R v l => (h b R v l).ge))

lemma work_pos (busy : 0 < n + D.card) (k : ℕ) : 0 < work k n D := by
  unfold work weight
  rw [Nat.succ_mul]
  omega

end Turnpike
