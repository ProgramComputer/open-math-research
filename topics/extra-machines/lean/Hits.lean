import Prefix
import Windows

/-! A hit before the next release produces an additional running job.
We use the capacity test on the original input before transferring
the same starts to the next input. -/
noncomputable section
namespace Extra
open Finset
variable {Ω : Type} {m n i : ℕ} {x : Input} {t : ℝ}

def occupied (A : Ω → Policy m n) (x : Input) (i : ℕ) (t : ℝ) : Set Ω :=
  {w | ∃ b : Finset Idx, b ⊆ x.jobs ∧ b.card = i ∧
    ∀ j ∈ b, (A w).run (stop x i n t) j < t ∧
      t + dur (size i) / 2 ≤ (A w).run (stop x i n t) j + x.len j}

def late (A : Ω → Policy m n) (x : Input) (i : ℕ) (t : ℝ) : Set Ω :=
  {w | ∀ j ∈ block (i+1) (size (i+1)),
    t + dur (size i) / 8 ≤ (A w).run (stop x i n t) j}

def endpt (i : ℕ) (t : ℝ) (k : ℕ) := t + ((k : ℝ)+1) * (dur (size (i+1))/4)

def hit (A : Ω → Policy m n) (x : Input) (i : ℕ) (t : ℝ) (k : ℕ) : Set Ω :=
  {w | w ∈ occupied A x i t ∧ ∃ j ∈ block (i+1) (size (i+1)),
    t + (k : ℝ) * (dur (size (i+1))/4) ≤ (A w).run (stop x i n t) j ∧
    (A w).run (stop x i n t) j < endpt i t k}
lemma endBounds {k : ℕ} (hk : k < bins i) :
    t < endpt i t k ∧ endpt i t k ≤ t + dur (size i) / 8 := by
  unfold endpt
  have h := dur_pos (size_pos (i+1))
  have a : (k : ℝ) + 1 ≤ bins i := by exact_mod_cast hk
  constructor
  · exact lt_add_of_pos_right _ (by positivity)
  · linarith [mul_le_mul_of_nonneg_right a h.le,slot_area i]

lemma covered (A : Ω → Policy m n) (h : Past i t x) (hn : 2 * size (i+1) ≤ n) :
    occupied A x i t ⊆ late A x i t ∪ someBin (hit A x i t) (bins i) := by
  intro w hw
  by_cases hd : w ∈ late A x i t
  · exact Or.inl hd
  change ¬ ∀ j ∈ block (i+1) (size (i+1)),
    t + dur (size i) / 8 ≤ (A w).run (stop x i n t) j at hd
  obtain ⟨j,hj⟩ := not_forall.mp hd
  obtain ⟨hb,hh⟩ := not_imp.mp hj
  obtain ⟨hj',e,_⟩ := fromNew (x := x) (t := t) hb
  obtain ⟨hj'',e',_⟩ := realNames (n := n) h j hj'
  have hl := ((A w).ok _ (legalStop h hn)).1 j hj''
  rw [e',e] at hl
  have he : t + (bins i : ℝ) * (dur (size (i+1))/4) = t + dur (size i) / 8 := by
    linarith [slot_area i]
  obtain ⟨k,hk,a,b⟩ := binOf t _ _ hl (bins i) (lt_of_lt_of_eq (lt_of_not_ge hh) he.symm)
  exact Or.inr ⟨k,hk,hw,j,hb,a,b⟩

end Extra
end
