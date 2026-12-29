import PackingClaim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace WorstFit
open Multiset
open scoped Classical
variable {s t u v x y : ℝ} {B C L P R U W : Bins}

def num (B : Bins) : ℝ := B.card
@[simp] theorem num_zero : num 0 = 0 := by simp [num]
@[simp] theorem num_cons : num (u ::ₘ B) = num B + 1 := by simp [num]
theorem num_nonneg (B : Bins) : 0 ≤ num B := by unfold num; positivity

def All (s : ℝ) (B : Bins) : Prop := ∀ u ∈ B, s ≤ u
@[simp] theorem all_zero : All s 0 := by simp [All]
@[simp] theorem all_cons : All s (v ::ₘ B) ↔ s ≤ v ∧ All s B :=
  forall_mem_cons

theorem All.down (h : All t B) (hst : s ≤ t) : All s B :=
  fun u hu => hst.trans (h u hu)

def Split (B : Bins) : Prop := ∀ u R, B = u ::ₘ R → ∀ v ∈ R, 1 < u + v
def UnitLoads (B : Bins) : Prop := ∀ u ∈ B, 0 < u ∧ u ≤ 1
structure Valid (B : Bins) : Prop where
  unit : UnitLoads B
  sep : Split B

theorem extract (hu : u ∈ B) : ∃ L, B = u ::ₘ L := by
  induction B using Multiset.induction_on with
  | empty => simp at hu
  | cons v R ih =>
    rcases mem_cons.mp hu with h|h
    · exact ⟨R, by rw [h]⟩
    obtain ⟨L,rfl⟩ := ih h
    exact ⟨v ::ₘ L, cons_swap _ _ _⟩

theorem Split.tail (h : Split (u ::ₘ B)) : Split B := by
  rintro v R rfl w hw
  rw [cons_swap] at h
  exact h v _ rfl w (mem_cons_of_mem hw)

theorem Split.cons (h : Split B) (hh : ∀ v ∈ B, 1 < u + v) : Split (u ::ₘ B) := by
  intro a L eq
  rcases cons_eq_cons.mp eq with ⟨rfl,rfl⟩|⟨_,R,rfl,rfl⟩
  · exact hh
  rw [forall_mem_cons]
  exact ⟨by rw [add_comm]; exact hh _ (mem_cons_self ..), h _ _ rfl⟩

theorem Valid.tail (h : Valid (u ::ₘ B)) : Valid B :=
  ⟨(forall_mem_cons.mp h.unit).2,h.sep.tail⟩
theorem Valid.head (h : Valid (u ::ₘ B)) : 0 < u ∧ u ≤ 1 :=
  (forall_mem_cons.mp h.unit).1

variable {f : Bool}
theorem Step.valid (m : Step f x W U) (hw : Valid W) (hx : 0 < x) (h : x ≤ 1) : Valid U := by
  cases m with
  | start A hf =>
    exact ⟨forall_mem_cons.mpr ⟨⟨hx,h⟩,hw.unit⟩, hw.sep.cons (by
      intro v hv; rw [add_comm]; exact hf v hv)⟩
  | add a A fit _ =>
    refine ⟨forall_mem_cons.mpr ⟨⟨add_pos hw.head.1 hx,fit⟩,hw.tail.unit⟩,
      hw.tail.sep.cons ?_⟩
    intro v hv
    linarith [hw.sep _ _ rfl v hv]

theorem Step.volume (m : Step f x W U) : U.sum = W.sum + x := by
  cases m <;> simp only [sum_cons] <;> ring

theorem Step.count (m : Step f x W U) : num W ≤ num U := by
  cases m <;> simp

theorem Step.positive (m : Step f x W U) : 1 ≤ num U := by
  cases m <;> rw [num_cons] <;> exact le_add_of_nonneg_left (num_nonneg _)

theorem above (h : ∀ u ∈ B, s < u) (ht : s < t) :
    ∃ y, s < y ∧ y < t ∧ All y B := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨(s+t)/2, by linarith, by linarith, all_zero⟩
  | cons v B ih =>
    rw [forall_mem_cons] at h
    obtain ⟨y,hy,yt,hB⟩ := ih h.2
    exact ⟨min v y,lt_min h.1 hy,lt_of_le_of_lt (min_le_right ..) yt,
      all_cons.mpr ⟨min_le_left ..,hB.down (min_le_right ..)⟩⟩


end WorstFit
end
