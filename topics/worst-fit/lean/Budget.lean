import Scales

noncomputable section
namespace WorstFit
open Multiset
open scoped Classical
variable {s t u v x y : ℝ} {B C L P R U W : Bins}

variable {a d : Scale}

/-- A bin below the linear range keeps one unit only if some
active comparison bin has less than full credit. -/
def H (a : Scale) (B : Bins) (u : ℝ) : ℝ :=
  if a.t < u then 3 else if u < 1-a.t ∧ All a.t B then 0 else 1 + F a u

def budget (a : Scale) (B W : Bins) := (W.map (H a B)).sum
def debt (a : Scale) (B : Bins) := (B.map (fun v => 1 - F a v)).sum

@[simp] theorem bzero : budget a B 0 = 0 := by simp [budget]
@[simp] theorem dzero : debt a 0 = 0 := by simp [debt]
@[simp] theorem bcons : budget a B (u ::ₘ W) = H a B u + budget a B W := by
  simp [budget]
@[simp] theorem dcons : debt a (u ::ₘ B) = 1 - F a u + debt a B := by
  simp [debt]

theorem fullDebt (h : All a.t B) : debt a B = 0 := by
  induction B using Multiset.induction_on with
  | empty => exact dzero
  | cons v R ih =>
    rw [all_cons] at h
    rw [dcons, highF h.1, ih h.2]
    ring

theorem highH (B : Bins) (h : a.t < u) : H a B u = 3 := by simp [H,h]
theorem lowH (h : u < 1-a.t) (k : All a.t B) : H a B u = 0 := by
  simp [H,k,h,show ¬a.t < u by linarith [a.lo]]
theorem activeH (h : u < 1-a.t) (k : ¬All a.t B) : H a B u = 1 := by
  simp [H,h,k,show ¬a.t < u by linarith [a.lo],lowF h.le]

theorem midH (B : Bins) (l : 1-a.t ≤ u) (h : u ≤ a.t) : H a B u = 1 + lin a u := by
  simp [H,not_lt.mpr l,not_lt.mpr h,midF l h]

theorem baseH (h : 1-a.t ≤ u ∨ ¬All a.t B) : 1 + F a u ≤ H a B u := by
  by_cases p : a.t < u
  · rw [highH _ p]; linarith [le_oneF a u]
  have k : ¬(u < 1-a.t ∧ All a.t B) := by
    rintro ⟨g,r⟩
    exact h.elim (not_le.mpr g) (fun j => j r)
  simp [H,p,k]

theorem nonnegH (a : Scale) (B : Bins) (u : ℝ) : 0 ≤ H a B u := by
  unfold H
  split_ifs <;> linarith [nonnegF a u]

theorem le_three (a : Scale) (B : Bins) (u : ℝ) : H a B u ≤ 3 := by
  unfold H
  split_ifs <;> linarith [le_oneF a u]

theorem belowH (B : Bins) (h : u < a.t) : H a B u < 2 := by
  unfold H
  simp only [not_lt.mpr h.le, ↓reduceIte]
  split <;> linarith [belowF h]

theorem increaseH (B P : Bins) (h : d.t ≤ a.t) (hu : 1/2 ≤ u) :
    H a B u ≤ H d P u := by
  rcases lt_or_ge d.t u with p|p
  · rw [highH _ p]; exact le_three ..
  have h₁ : ¬u < 1-a.t := by linarith [a.lo]
  have h₂ : ¬u < 1-d.t := by linarith [d.lo]
  simp only [H,not_lt.mpr (p.trans h),not_lt.mpr p,h₁,h₂,false_and,↓reduceIte]
  linarith [increaseF h hu]

theorem upperBudget (a : Scale) (B W : Bins) : budget a B W ≤ 3 * num W := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons v R ih => rw [bcons,num_cons]; linarith [le_three a B v]

theorem increaseBudget (B P : Bins) (h : d.t ≤ a.t) (hw : All (1/2) W) :
    budget a B W ≤ budget d P W := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons v R ih =>
    rw [all_cons] at hw
    rw [bcons,bcons]
    exact add_le_add (increaseH B P h hw.1) (ih hw.2)

theorem fullBudget (a : Scale) (B : Bins) (hw : ∀ u ∈ W, a.t < u) :
    budget a B W = 3 * num W := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons v R ih =>
    rw [forall_mem_cons] at hw
    rw [bcons,highH B hw.1,ih hw.2,num_cons]
    ring

def Exception (a : Scale) (u : ℝ) (B : Bins) : Prop :=
  All a.t B ∨ ∃ v R, B = v ::ₘ R ∧ v ≤ u ∧ All a.t R
def Guard (a : Scale) (W B : Bins) : Prop :=
  ∀ u ∈ W, u < 1-a.t → Exception a u B

/-- B contains the active comparison loads. The other loads have
already been credited in full, even if they later receive items. -/
def Account (a : Scale) (W C : Bins) : Prop :=
  ∃ B P, C = B + P ∧ Guard a W B ∧ 2 * num C ≤ budget a B W + debt a B

theorem guard_high (a : Scale) (B : Bins) (hw : All (1/2) W) : Guard a W B := by
  intro u hu h
  linarith [a.lo,hw u hu]

theorem guard_cons (h : Guard a W B) (k : u < 1-a.t → Exception a u B) :
    Guard a (u ::ₘ W) B := forall_mem_cons.mpr ⟨k,h⟩

end WorstFit
end
