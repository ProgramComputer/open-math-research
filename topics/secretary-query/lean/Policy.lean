import QueryClaim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Query
open Finset
open scoped Classical

def p : ℝ := 7/19
def q : ℝ := 12/19
def six (y : Bool) (j : ℕ) : ℝ :=
  (if j = 0 then (if y then 29 else 48)
   else if j = 5 then (if y then 55 else 36) else 36) / 228
def eight (j : ℕ) : ℝ :=
  (if j = 0 then 57 else if j = 7 then 9 else 85) / 576

def mass (n r : ℕ) (y : Bool) (j : ℕ) : ℝ :=
  if 9 ≤ n ∧ r = 6 then six y j else
  if 9 ≤ n ∧ r = 8 then eight j else 1 / r

def policy : Rule where
  weight := mass
  retry n r := decide (9 ≤ n ∧ r = 8)
  pos n r y j _ := by
    unfold mass six eight
    split_ifs <;> positivity
  total n r y hr := by
    by_cases h : 9 ≤ n ∧ r = 6
    · obtain ⟨h,rfl⟩ := h
      cases y <;> norm_num [sum_range_succ,mass,h,six]
    by_cases g : 9 ≤ n ∧ r = 8
    · obtain ⟨g,rfl⟩ := g
      norm_num [sum_range_succ,mass,g,eight]
    have hp : (r:ℝ) ≠ 0 := by positivity
    simp [mass,h,g,sum_const,nsmul_eq_mul,hp]

theorem slot_lt {t : OrderKey} {r i : ℕ} (hi : i < r) : slot t r i < r := by
  have hh : (range r).filter (fun j => t j < t i) ⊂ range r := by
    refine ⟨filter_subset _ _,fun h => ?_⟩
    exact (lt_irrefl (t i)) (mem_filter.mp (h (mem_range.mpr hi))).2
  simpa [slot] using card_lt_card hh

theorem slot_mono {t : OrderKey} {r i j : ℕ} (hi : i < r) (h : t i < t j) :
    slot t r i < slot t r j := by
  apply card_lt_card
  constructor
  · intro k hk
    rw [mem_filter] at hk ⊢
    exact ⟨hk.1, lt_trans hk.2 h⟩
  · intro f
    exact (lt_irrefl (t i)) (mem_filter.mp (f (mem_filter.mpr ⟨mem_range.mpr hi,h⟩))).2

theorem first_iff {t : OrderKey} {r : ℕ} :
    slot t r 0 = 0 ↔ ∀ k < r, ¬ t k < t 0 := by
  simp [slot,filter_eq_empty_iff]

theorem best_last {t : OrderKey} {r : ℕ} (ht : Function.Injective t)
    (h : slot t r 0 + 1 = r) (k : ℕ) (hk : k < r) (hp : 0 < k) : t k < t 0 := by
  rcases lt_trichotomy (t k) (t 0) with e|e|e
  · exact e
  · exact (hp.ne' (ht e)).elim
  · have : 0 < r := by omega
    have := slot_mono this e
    have := slot_lt (t := t) hk
    omega

theorem last_six {t : OrderKey} (ht : Function.Injective t)
    (h : slot t 8 0 = 7) : slot t 6 0 = 5 := by
  have a : (range 6).filter (fun j => t j < t 0) = (range 6).erase 0 := by
    ext i
    rw [mem_erase,mem_filter,mem_range]
    exact ⟨fun ⟨hi,e⟩ => ⟨fun g => by subst i;exact lt_irrefl _ e,hi⟩,
      fun ⟨e,hi⟩ => ⟨hi,best_last ht (by omega : slot t 8 0 + 1 = 8) i (by omega) (by omega)⟩⟩
  unfold slot
  rw [a,card_erase_of_mem (mem_range.mpr (by decide)),card_range]

theorem earned (n r : ℕ) (t : OrderKey) (b : Mask) (hr : 0 < r) :
    mass n r (signal n t r b) (slot t r 0) ≤ score policy n t r b := by
  let f := fun j => if wins policy n t r j then policy.weight n r (signal n t r b) j else 0
  have h : ∀ j ∈ range r, 0 ≤ f j := by
    intro j hj
    unfold f
    split
    · exact policy.pos _ _ _ _ (mem_range.mp hj)
    · exact le_rfl
  have w : wins policy n t r (slot t r 0) := Or.inl rfl
  have g := single_le_sum h (mem_range.mpr (slot_lt (t := t) hr))
  simp only [f,w,↓reduceIte] at g
  exact g

end Query
end
