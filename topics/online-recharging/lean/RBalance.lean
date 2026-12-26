import RBase

/-! Storage feasibility reduces to interval tests on the observed path. -/
noncomputable section
namespace Recharge

variable {p : Box} {s t : ℕ} {d q : Path}

def draw (p : Box) (x : Path) (s : ℕ) : ℕ → ℝ
  | 0 => 0
  | t+1 => if s ≤ t then draw p x s t + debit p t (x t) else 0

lemma draw_empty (p : Box) (x : Path) (h : t ≤ s) : draw p x s t = 0 := by
  cases t with
  | zero => rfl
  | succ t => rw [draw, ite_eq_right (show ¬ s ≤ t by omega)]

lemma draw_succ (p : Box) (x : Path) (h : s ≤ t) :
    draw p x s (t+1) = draw p x s t + debit p t (x t) := by
  rw [draw, ite_eq_left h]

def free (p : Box) (x : Path) : ℕ → ℝ
  | 0 => 0
  | i+1 => max 0 (free p x i + debit p i (x i))

lemma free_nn (p : Box) (x : Path) (t : ℕ) : 0 ≤ free p x t := by
  cases t with
  | zero => exact le_rfl
  | succ t => exact le_max_left _ _

lemma active_interval (p : Box) (x : Path) (t : ℕ) :
    ∃ s, s ≤ t ∧ free p x t = draw p x s t := by
  induction t with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ t ih =>
    obtain ⟨s,hs,h⟩ := ih
    rw [free]
    rcases le_total (free p x t + debit p t (x t)) 0 with neg|pos
    · exact ⟨t+1,le_rfl,by rw [max_eq_left neg, draw_empty _ _ le_rfl]⟩
    · exact ⟨s,hs.trans t.le_succ,by rw [max_eq_right pos, draw_succ _ _ hs,h]⟩

lemma draw_bound (hf : Feasible p d q) (hs : s ≤ t) (ht : t ≤ p.n) :
    draw p (fun i => d i - q i) s t ≤ p.B := by
  obtain ⟨b,_,hb,step⟩ := hf
  have aux : draw p (fun i => d i - q i) s t ≤ b s - b t := by
    induction t,hs using Nat.le_induction with
    | base => rw [draw_empty _ _ le_rfl, sub_self]
    | succ t st ih =>
      rw [draw_succ _ _ st]
      linarith only [ih (Nat.le_of_succ_le ht), (step t ht).2.2]
  exact aux.trans ((sub_le_self _ (hb t ht).1).trans (hb s (hs.trans ht)).2)

lemma from_intervals (hq : ∀ i, i < p.n → 0 ≤ q i)
    (hr : ∀ i, i < p.n → d i - q i ≤ p.release i)
    (hc : ∀ s t, s ≤ t → t ≤ p.n → draw p (fun i => d i - q i) s t ≤ p.B) :
    Feasible p d q := by
  let x : Path := fun i => d i - q i
  refine ⟨fun t => p.B - free p x t,by simp [free],?_,?_⟩
  · intro t ht
    obtain ⟨s,hs,h⟩ := active_interval p x t
    exact ⟨sub_nonneg.mpr (h.trans_le (hc s t hs ht)),sub_le_self _ (free_nn _ _ _)⟩
  · intro i hi
    refine ⟨hq i hi, hr i hi,?_⟩
    change p.B - free p x (i+1) ≤ p.B - free p x i - debit p i (x i)
    rw [free, sub_sub]
    exact sub_le_sub_left (le_max_right _ _) _

lemma slot_limits (hf : Feasible p d q) {i : ℕ} (hi : i < p.n) :
    0 ≤ q i ∧ d i - q i ≤ p.release i ∧ d i - q i ≤ p.B := by
  obtain ⟨b,_,hb,step⟩ := hf
  obtain ⟨a,r,h⟩ := step i hi
  exact ⟨a,r,(debit_ge p i _).trans ((sub_nonneg.mp ((hb (i+1) hi).1.trans h)).trans
    (hb i hi.le).2)⟩

end Recharge
