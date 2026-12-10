import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Algebra
import Mathlib.LinearAlgebra.Vandermonde

namespace Semaev

variable {K : Type*} [Field K] [Algebra (ZMod 2) K]
variable {n k : ℕ}

private theorem frobenius_fixes_binary_coeff [CharP K 2] (m : ℕ) (c : ZMod 2) :
    iterateFrobenius K 2 m (algebraMap (ZMod 2) K c) = algebraMap (ZMod 2) K c := by
  have hval : c.val < 2 := ZMod.val_lt c
  have hcases : c.val = 0 ∨ c.val = 1 := by omega
  rcases hcases with h | h
  · have hc : c = 0 := ZMod.val_injective 2 (h.trans ZMod.val_zero.symm)
    simp [hc]
  · have hc : c = 1 := ZMod.val_injective 2 (h.trans (ZMod.val_one (n := 2)).symm)
    simp [hc]

/-- Independence of conjugates after any linear projection implies
independence of the lifted binary coordinates after the same projection. -/
theorem coordinate_transfer (e : Module.Basis (Fin n) (ZMod 2) K)
    (z : K) (hz : Function.Injective (fun i : Fin n => z ^ (2 ^ i.val)))
    {X W : Type*} [AddCommGroup W] [Module K W]
    (f : X → K) (L : (X → K) →ₗ[K] W)
    (hf : LinearIndependent K (fun i : Fin n => L (fun x => f x ^ (2 ^ i.val)))) :
    LinearIndependent K (fun j : Fin n => L (fun x => algebraMap (ZMod 2) K (e.repr (f x) j))) := by
  classical
  let _ : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  let σ (i : Fin n) : K →+* K := iterateFrobenius K 2 i.val
  let row (i j : Fin n) : K := σ i (e j)
  let coord (j : Fin n) (x : X) : K := algebraMap (ZMod 2) K (e.repr (f x) j)
  have expand (i : Fin n) (y : K) :
      σ i y = ∑ j, algebraMap (ZMod 2) K (e.repr y j) * row i j := by
    conv_lhs => rw [← e.sum_repr y]
    simp only [map_sum, Algebra.smul_def, map_mul, σ, row, frobenius_fixes_binary_coeff]
  have hσ : LinearIndependent K (fun i : Fin n => fun y : K => σ i y) := by
    apply (linearIndependent_monoidHom K K).comp (fun i => (σ i).toMonoidHom)
    intro i j hij
    exact hz (congrArg (fun g : K →* K => g z) hij)
  have hrow : LinearIndependent K row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply (Fintype.linearIndependent_iff.mp hσ) c
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    simp_rw [expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have hj : ∑ i, c i * row i j = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using
        congrFun hc j
    calc
      (∑ i, c i * (algebraMap (ZMod 2) K (e.repr y j) * row i j)) =
          (∑ i, c i * row i j) * algebraMap (ZMod 2) K (e.repr y j) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => by ac_rfl)
      _ = 0 := by rw [hj, zero_mul]
  have hspan : Submodule.span K (Set.range row) = ⊤ :=
    hrow.span_eq_top_of_card_eq_finrank' (Module.finrank_fintype_fun_eq_card K).symm
  let A : (Fin n → K) →ₗ[K] (X → K) :=
    { toFun := fun v => ∑ j, v j • coord j
      map_add' := by
        intro v w
        change (∑ j, (v j + w j) • coord j) = _
        simp only [add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c v
        change (∑ j, (c * v j) • coord j) = c • (∑ j, v j • coord j)
        simp only [mul_smul, Finset.smul_sum] }
  have hchange (i : Fin n) : A (row i) = fun x => f x ^ (2 ^ i.val) := by
    funext x
    change (∑ j, row i j • coord j) x = _
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, coord]
    change (∑ j, row i j * algebraMap (ZMod 2) K (e.repr (f x) j)) = σ i (f x)
    rw [expand]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have hw' : L (A w) = 0 := by
    change L (∑ j, w j • coord j) = 0
    rw [map_sum]
    simp only [map_smul]
    exact hw
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun K (v := row) (x := w)).mp
    (by rw [hspan]; trivial)
  rw [← hv, map_sum, map_sum] at hw'
  simp only [map_smul, hchange] at hw'
  have hzero := Fintype.linearIndependent_iff.mp hf v hw'
  rw [← hv]
  simp [hzero]

omit [Algebra (ZMod 2) K] in
theorem exists_frobenius_conjugates_injective [Fintype K]
    (hcard : Fintype.card K = 2 ^ n) (hn : 1 ≤ n) :
    ∃ z : K, Function.Injective (fun i : Fin n => z ^ (2 ^ i.val)) := by
  by_cases hn1 : n = 1
  · subst n
    exact ⟨1, fun i j _ => Subsingleton.elim i j⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have horder : orderOf g = 2 ^ n - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card, hcard]
  have hbound (i : Fin n) : 2 ^ i.val < orderOf g := by
    rw [horder]
    have hipow : 2 ^ i.val ≤ 2 ^ (n - 1) :=
      Nat.pow_le_pow_right (by decide) (by have := i.isLt; omega)
    have hpow : 1 < 2 ^ (n - 1) := by
      have h := Nat.pow_lt_pow_right (a := 2) (m := 0) (n := n - 1)
        (by decide) (by omega)
      simpa using h
    have hsucc : 2 ^ n = 2 ^ (n - 1) * 2 := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    omega
  refine ⟨(g : K), ?_⟩
  intro i j hij
  have hu : g ^ (2 ^ i.val) = g ^ (2 ^ j.val) := Units.ext (by simpa using hij)
  have hp := pow_injOn_Iio_orderOf (x := g) (hbound i) (hbound j) hu
  exact Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) hp)

/-- Distinct binary Frobenius conjugates certify linear independence of the
first `k` powers by a Vandermonde matrix. -/
theorem linearIndependent_powers_of_frobenius_conjugates_injective
    (z : K) (hz : Function.Injective (fun i : Fin n => z ^ (2 ^ i.val))) (hk : k ≤ n) :
    LinearIndependent (ZMod 2) (fun i : Fin k => z ^ i.val) := by
  let _ : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have hfull : LinearIndependent (ZMod 2) (fun i : Fin n => z ^ i.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    let V := Matrix.vandermonde (fun i : Fin n => z ^ (2 ^ i.val))
    have hV : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).2
      (isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hz))
    have hzero : V.mulVec (fun i => algebraMap (ZMod 2) K (c i)) = V.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      funext i
      have hi := congrArg (iterateFrobenius K 2 i.val) hc
      simp only [map_zero, map_sum, Algebra.smul_def, map_mul, map_pow,
        frobenius_fixes_binary_coeff] at hi
      simpa only [V, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply,
        ← iterateFrobenius_def, Pi.zero_apply, mul_comm] using hi
    have hc0 := Matrix.mulVec_injective_of_isUnit hV hzero
    apply (algebraMap (ZMod 2) K).injective
    simpa using congrFun hc0 j
  exact hfull.comp (Fin.castLEEmb hk) (Fin.castLEEmb hk).injective

end Semaev
