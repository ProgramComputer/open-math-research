import IntermediateOriginalDeterminant
import IntermediateOrderedExterior
import IntermediateAngularMiddle
import RepositoryBoundedInterlacing

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleBounds LongCycleFinite Real OpenMathResearch.LongCycleExcedances

theorem original_intermediate_interlacing (slab : Fin 9) {n k : ℕ}
    (hn : 1000 ≤ n) (hN : n < 10000) (hc : 4*k ≤ n) (hK : n ≤ 20*k)
    (hsize : 10000 ≤ linearSlabX slab*k) (hlo : cutoffSlabLower slab*k ≤ n)
    (hhi : n ≤ linearSlabX slab*k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
  have hk : 2 ≤ j+2 := by omega
  obtain ⟨f,hf,hfront⟩ := original_intermediate_exterior_roots hn hN hc hK
  obtain ⟨m,hm,hmiddle⟩ := intermediate_determinant_middle_witnesses (k:=j+2)
    (show 144 ≤ n by omega) (enumerator n (j+2)) (enumerator (n+1) (j+2)) (by
      intro θ hS hC hU
      have hd := intermediate_original_determinant slab hsize hlo hhi hS hC hU
      have hp := (show (0:ℝ) < 93581/10^6 by norm_num).trans hd
      simpa only [scaledOriginalDeterminant,angularOriginalRow_eq_eval] using hp)
  obtain ⟨hstart,hhalf,_,he⟩ := intermediate_integer_middle_first_sample (n:=n) (by omega)
  have hcap : exp (-exteriorIntegerSeamLog n) ≤ 1 :=
    he.le.trans (angular_modulus_lt_one ⟨hstart,hhalf⟩).le
  obtain ⟨u,hu,hw⟩ := join_signed_root_moduli (P:=(enumerator n (j+2)).eval)
    (Q:=(enumerator (n+1) (j+2)).eval) (exp_pos _) hcap f hf hfront m hm hmiddle
  exact original_interlacing_of_literal_half_roots hk (by omega) u hu hw

/-- Four explicit ranges with no lower or upper size exceptions. -/
theorem original_interlacing_four_intermediate_ranges {n k : ℕ}
    (h : (1667 ≤ k ∧ 4*k ≤ n ∧ n ≤ 6*k) ∨
         (1000 ≤ k ∧ 6*k ≤ n ∧ n ≤ 10*k) ∨
         (625 ≤ k ∧ 10*k ≤ n ∧ n ≤ 16*k) ∨
         (455 ≤ k ∧ 16*k ≤ n ∧ n ≤ 20*k)) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  by_cases big : 10000 ≤ n
  · apply original_bounded_aspect_interlacing big <;> omega
  rcases h with h|h|h|h
  · exact original_intermediate_interlacing (0 : Fin 9) (by omega) (by omega) (by omega) (by omega)
      (show 10000 ≤ 6*k by omega) (show 4*k ≤ n by omega) (show n ≤ 6*k by omega)
  · exact original_intermediate_interlacing (1 : Fin 9) (by omega) (by omega) (by omega) (by omega)
      (show 10000 ≤ 10*k by omega) (show 6*k ≤ n by omega) (show n ≤ 10*k by omega)
  · exact original_intermediate_interlacing (2 : Fin 9) (by omega) (by omega) (by omega) (by omega)
      (show 10000 ≤ 16*k by omega) (show 10*k ≤ n by omega) (show n ≤ 16*k by omega)
  · exact original_intermediate_interlacing (3 : Fin 9) (by omega) (by omega) (by omega) (by omega)
      (show 10000 ≤ 22*k by omega) (show 16*k ≤ n by omega) (show n ≤ 22*k by omega)

#check original_interlacing_four_intermediate_ranges
#print axioms original_intermediate_interlacing
#print axioms original_interlacing_four_intermediate_ranges
end RepositoryQuotientAudit
