import KWWindow
import KWDescent

noncomputable section
namespace Semaev
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {m r k n : ℕ}

theorem conjugate_independence (z a c : K) (hc : c ≠ 0) (hcard : Fintype.card K = 2^n)
    (hz : Function.Injective (fun i : Fin n => z ^ (2 ^ i.val)))
    (hr : 2 ≤ r) (hm : m = r+1) (hk : r+1 ≤ k) (hn : r+1 ≤ n)
    (hsize : n-1 ≤ m*(k-r)*r) :
    LinearIndependent K (fun i : Fin n =>
      (filtered (Input m k) K (m*r-1)).mkQ
        ((descended (powers k z) a c m) ^ (2 ^ i.val))) := by
  let f := descended (powers k z) a c m
  let g := leading (powers k z) c m r
  let S := filtered (Input m k) K (m*r-1)
  have hd : m*r-1 < Fintype.card (Fin m × Fin r) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have : 0 < m*r := Nat.mul_pos (by omega) (by omega)
    omega
  rw [Fintype.linearIndependent_iff]
  intro w hw i
  obtain ⟨v,hv⟩ := isolate z hcard hz hr hm hk hn hsize i
  have hsum : LeDeg (m*r-1) (∑ t : Fin n, w t • f ^ (2 ^ t.val)) := by
    apply (Submodule.Quotient.mk_eq_zero S).mp
    rw [← Submodule.mkQ_apply, map_sum]
    simp only [map_smul]
    exact hw
  have he (t : Fin n) : polar v (f ^ (2 ^ t.val)) =
      c ^ (2 ^ t.val) * (if t = i then 1 else 0) := by
    have herr : LeDeg (m*r-1) (f ^ (2 ^ t.val) - g ^ (2 ^ t.val)) := by
      have e := (leading_error (powers k z) a c hr hm).frobenius t.val
      have hsub : (f - g) ^ (2 ^ t.val) = f ^ (2 ^ t.val) - g ^ (2 ^ t.val) := by
        funext x
        simp only [Pi.pow_apply, Pi.sub_apply, sub_pow_char_pow]
      rw [← hsub]
      exact e
    have heq := polar_eq_zero_of_leDeg v herr hd
    rw [map_sub, sub_eq_zero] at heq
    rw [heq]
    unfold g
    rw [leading_raised z c t, map_smul, hv, smul_eq_mul]
  have h0 := polar_eq_zero_of_leDeg v hsum hd
  simp only [map_sum, map_smul, he, smul_eq_mul] at h0
  simpa [mul_ite, hc] using h0
end Semaev
