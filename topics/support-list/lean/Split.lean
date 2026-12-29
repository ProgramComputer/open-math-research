import SupportClaim
import Mathlib.Data.Finset.Prod

open Finset

namespace Alloc

private theorem join_inv (A U V : Finset ℕ) (hu : U ⊆ A)
    (hv : ∀ x ∈ V, x ∉ A) : (U ∪ V) ∩ A = U ∧ (U ∪ V) \ A = V := by
  constructor <;> ext x <;> simp only [mem_inter, mem_union, mem_sdiff] <;>
    have h := fun hx : x ∈ U => hu hx <;> have k := hv x <;> grind

/-- Partition the sample into its supported and unsupported sites. -/
theorem fiber (A : Finset ℕ) (hs : A ⊆ range 37) (j : ℕ) (hj : j ≤ 6) :
    (((range 37).powersetCard 6).filter fun t => (t ∩ A).card = j).card =
      A.card.choose j * (37 - A.card).choose (6-j) := by
  have hc : (range 37 \ A).card = 37 - A.card := by
    rw [card_sdiff_of_subset hs, card_range]
  rw [← hc, ← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_bij' (fun t _ => (t ∩ A, t \ A)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht, he⟩ := mem_filter.mp ht
    obtain ⟨ht, hc⟩ := mem_powersetCard.mp ht
    have h : t \ A = t \ (t ∩ A) := by
      ext x
      simp only [mem_sdiff, mem_inter]
      grind
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, he⟩, ?_⟩
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨ht (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    · change (t \ A).card = _
      rw [h, card_sdiff_of_subset inter_subset_left, he, hc]
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := mem_product.mp h
    obtain ⟨hu, hcu⟩ := mem_powersetCard.mp hu
    obtain ⟨hv, hcv⟩ := mem_powersetCard.mp hv
    have hdis : Disjoint u v := disjoint_sdiff.mono hu hv
    refine mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset (hu.trans hs) (hv.trans sdiff_subset), ?_⟩, ?_⟩
    · rw [card_union_of_disjoint hdis, hcu, hcv, Nat.add_sub_of_le hj]
    · rw [(join_inv A u v hu (fun _ hx => (mem_sdiff.mp (hv hx)).2)).1, hcu]
  · intro t _
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    grind
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := mem_product.mp h
    exact Prod.ext_iff.mpr (join_inv A u v (mem_powersetCard.mp hu).1
      (fun _ hx => (mem_sdiff.mp ((mem_powersetCard.mp hv).1 hx)).2))

end Alloc
