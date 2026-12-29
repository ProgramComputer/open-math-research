import Six
noncomputable section
namespace Query
open Finset
open scoped Classical

theorem retry_gain {n : ℕ} {t : OrderKey} (hn : 9 ≤ n) (ht : Function.Injective t)
    (last : slot t 8 0 = 7) (late : ¬ early t) (b : Mask) :
    94/576 ≤ score policy n t 8 b := by
  unfold early at late
  push Not at late
  obtain ⟨k,hk,he⟩ := late
  have pre : t k < t 7 := lt_of_le_of_ne he (fun g => by have := ht g; omega)
  have below := best_last ht (by omega : slot t 8 0 + 1 = 8) 7 (by decide) (by decide)
  let j := slot t 8 7
  have jpos : 0 < j := Nat.lt_of_le_of_lt (Nat.zero_le _)
    (slot_mono (show k < 8 by omega) pre)
  have jlt : j < 7 := by
    rw [← last]
    exact slot_mono (by decide) below
  have wj : wins policy n t 8 j :=
    Or.inr ⟨by simp [policy,hn], ⟨7,by decide,rfl,k,by omega,pre⟩,by omega,by omega⟩
  have w7 : wins policy n t 8 7 := Or.inl last.symm
  let f := fun i => if wins policy n t 8 i then policy.weight n 8 (signal n t 8 b) i else 0
  have small : ({j,7} : Finset ℕ) ⊆ range 8 := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    exact mem_range.mpr (by omega)
  have g : (∑ i ∈ ({j,7} : Finset ℕ), f i) ≤ score policy n t 8 b := by
    apply sum_le_sum_of_subset_of_nonneg small
    intro i hi _
    unfold f
    split
    · exact policy.pos _ _ _ _ (mem_range.mp hi)
    · exact le_rfl
  refine le_trans ?_ g
  rw [sum_pair jlt.ne]
  simp only [f,wj,w7,↓reduceIte]
  norm_num [policy,mass,eight,hn,jpos.ne',jlt.ne]

def lowEight (t : OrderKey) : ℝ :=
  if slot t 8 0 = 0 then 57/576 else
  if slot t 8 0 = 7 then (if early t then 9/576 else 94/576) else 85/576

theorem eight_bound {n : ℕ} {t : OrderKey} (hn : 9 ≤ n) (ht : Function.Injective t) :
    lowEight t ≤ draw p (n-9) (score policy n t 8) := by
  apply avg_ge
  intro b
  have l := earned n 8 t b (by decide)
  simp [mass,hn,eight] at l
  unfold lowEight
  split_ifs with h k g
  · simpa [h] using l
  · simpa [k] using l
  · exact retry_gain hn ht k g b
  · simpa [h,k] using l

theorem combine (t : OrderKey) :
    p*q^6 * (1/6) + p*q^8 * (1/8) + p*q^6/4332 ≤
    p*q^6 * lowSix t + p*q^8 * lowEight t := by
  by_cases hf : slot t 8 0 = 0
  · norm_num [lowSix,lowEight,hf,p,q]
  by_cases hl : slot t 8 0 = 7
  · by_cases he : early t <;> norm_num [lowSix,lowEight,hl,he,p,q]
  norm_num [lowSix,lowEight,hf,hl,p,q]

end Query
end
