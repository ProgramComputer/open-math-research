import Counts

noncomputable section
namespace Vote
open Finset
abbrev Nine := Profile 9 3

def pair (P : Nine) (x : Fin 3) := (univ.filter fun i => P.rank i x ≤ 2).card

theorem pair_mass (P : Nine) : ∑ x, pair P x = 18 := by
  have e (i : Fin 9) (j : ℕ) (hj : 1 ≤ j) (h : j ≤ 3) :
      ∑ x, (if P.rank i x = j then 1 else 0 : ℕ) = 1 := by
    obtain ⟨x,f,u⟩ := P.once i j hj h
    rw [sum_eq_single x]
    · simp [f]
    · exact fun y _ hy => ite_eq_right fun g => hy (u y g)
    · simp
  have f (x : Fin 3) : pair P x = ∑ i, ((if P.rank i x = 1 then 1 else 0) +
      (if P.rank i x = 2 then 1 else 0) : ℕ) := by
    have k : pair P x = ∑ i, if P.rank i x ≤ 2 then 1 else 0 := by simp [pair]
    rw [k]
    refine sum_congr rfl (fun i _ => ?_)
    have h := P.valid i x
    split_ifs <;> omega
  simp_rw [f]
  rw [sum_comm]
  simp_rw [sum_add_distrib, fun i => e i 1 (by decide) (by decide),
    fun i => e i 2 (by decide) (by decide)]
  simp

theorem pair_range (P : Nine) (x : Fin 3) : top P x ≤ pair P x ∧ pair P x ≤ 9 := by
  constructor
  · apply card_le_card
    intro i hi
    have e := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,by change P.rank i x = 1 at e; omega⟩
  · simpa [pair] using card_filter_le univ (fun i => P.rank i x ≤ 2)

def good (a b c d : ℕ) : Prop :=
  (3*c ≤ 4*a ∧ 3*d ≤ 4*b) ∨ (3*c+5 ≤ 4*a ∧ 3*d ≤ 4*b+7)

private theorem choose_counts (a b c d e f : ℕ)
    (h : a+c+e=9) (g : b+d+f=18) (u : a ≤ b ∧ b ≤ 9)
    (v : c ≤ d ∧ d ≤ 9) (w : e ≤ f ∧ f ≤ 9) :
    (good a b c d ∧ good a b e f) ∨ (good c d a b ∧ good c d e f) ∨
      (good e f a b ∧ good e f c d) := by
  unfold good
  by_cases ha : 5 ≤ a
  · exact Or.inl ⟨Or.inr (by omega),Or.inr (by omega)⟩
  by_cases hc : 5 ≤ c
  · exact Or.inr (Or.inl ⟨Or.inr (by omega),Or.inr (by omega)⟩)
  by_cases he : 5 ≤ e
  · exact Or.inr (Or.inr ⟨Or.inr (by omega),Or.inr (by omega)⟩)
  have X (i : ℕ) (hi : ¬ 5 ≤ i) : i ≤ 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases X a ha with xa|xa|xa <;> rcases X c hc with xc|xc|xc <;>
    rcases X e he with xe|xe|xe <;> omega

theorem cases3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by omega

theorem choose (P : Nine) :
    ∃ x, ∀ y, good (top P x) (pair P x) (top P y) (pair P y) := by
  have a := top_mass P (by decide)
  have b := pair_mass P
  have s (f : Fin 3 → ℕ) : ∑ i, f i = f 0 + f 1 + f 2 := by
    rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
    simp [add_assoc]
  rw [s] at a b
  have idd (x y : ℕ) : good x y x y := Or.inl (by omega)
  rcases choose_counts _ _ _ _ _ _ a b (pair_range P 0) (pair_range P 1)
    (pair_range P 2) with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · refine ⟨0,fun y => ?_⟩
    rcases cases3 y with rfl|rfl|rfl <;> first | apply idd | assumption
  · refine ⟨1,fun y => ?_⟩
    rcases cases3 y with rfl|rfl|rfl <;> first | apply idd | assumption
  · refine ⟨2,fun y => ?_⟩
    rcases cases3 y with rfl|rfl|rfl <;> first | apply idd | assumption

end Vote
end
