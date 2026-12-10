import KWIndependent
import KWRelation
import BinaryDegree
import CornerPoisson

namespace Semaev
variable {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K] {m r n k : ℕ}

theorem first_fall_powers (z : K) (hz : Function.Injective (fun i : Fin n => z ^ (2 ^ i.val)))
    (hcard : Fintype.card K = 2^n)
    (hr : 2 ≤ r) (hm : m = r+1) (hk : r+1 ≤ k) (hn : r+1 ≤ n)
    (hsize : n-1 ≤ m*(k-r)*r) (E : Module.Basis (Fin n) (ZMod 2) K)
    (a c : K) (hc : c ≠ 0) :
    FirstFallNext (m*r) (coordinates E (descended (powers k z) a c m)) := by
  let _ : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  let f := descended (powers k z) a c m
  have hd := descended_degree (powers k z) a c hr hm
  refine ⟨le_trans hr (Nat.le_mul_of_pos_left _ (by omega)),
    fun j => hd.projectBinary (E.coord j), ?_, ?_⟩
  · intro w hw
    let S := filtered (Input m k) K (m*r-1)
    have hli := coordinate_transfer E z hz f S.mkQ
      (conjugate_independence z a c hc hcard hz hr hm hk hn hsize)
    have h0 : (∑ j, (algebraMap (ZMod 2) K (w j)) •
        S.mkQ (fun x => algebraMap (ZMod 2) K (E.repr (f x) j))) = 0 := by
      simp only [← map_smul, ← map_sum]
      apply (Submodule.Quotient.mk_eq_zero S).mpr
      have e := hw.liftBinary (K := K)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
        coordinates] at e
      change LeDeg (m*r-1) _
      convert e using 1
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f]
    intro j
    apply (algebraMap (ZMod 2) K).injective
    rw [map_zero]
    exact Fintype.linearIndependent_iff.mp hli _ h0 j
  · let b : Fin m := ⟨0,by omega⟩
    let l : Fin k := ⟨0,by omega⟩
    let j : Fin n := ⟨0,by omega⟩
    let u := block (powers k z) b
    refine ⟨fun t i => E.coord j (u i * E t), ⟨j, (b,l), ?_⟩, ?_⟩
    · have e : u (b,l) = 1 := by simp [u, block, powers, l]
      dsimp only
      rw [e, one_mul]
      change E.repr (E j) j ≠ 0
      simp
    · have h := (linear_fall (powers k z) a c hr hm b).projectBinary (E.coord j)
      rw [project_linear_product E] at h
      exact h

theorem original : Sharpness := by
  intro K _ _ _ n m k hcard hm hk hkn hsize
  obtain ⟨z,hz⟩ := exists_frobenius_conjugates_injective hcard (by omega)
  refine ⟨powers k z, linearIndependent_powers_of_frobenius_conjugates_injective z hz hkn, ?_⟩
  intro E a c _ hc
  exact first_fall_powers z hz hcard (r := m-1) (by omega) (by omega)
    (by omega) (by omega) hsize E a c hc
end Semaev

namespace Semaev
/-- This includes k = ceil(n/m) once n ≥ 2m². -/
theorem index_scale (K : Type) [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (n m k : ℕ) (hcard : Fintype.card K = 2^n) (hm : 3 ≤ m)
    (hlarge : 2*m ≤ k) (hkn : k ≤ n) (hcover : n ≤ m*k) :
    ∃ ν : Fin k → K, LinearIndependent (ZMod 2) ν ∧
      ∀ (basis : Module.Basis (Fin n) (ZMod 2) K) (a c : K), a ≠ 0 → c ≠ 0 →
        FirstFallNext (m * (m-1)) (coordinates basis (descended ν a c m)) := by
  apply original K n m k hcard hm (by omega) hkn
  refine le_trans (Nat.sub_le _ _) (le_trans hcover ?_)
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  exact le_trans (show k ≤ (k-(m-1))*2 by omega)
    (Nat.mul_le_mul_left _ (by omega))
end Semaev
