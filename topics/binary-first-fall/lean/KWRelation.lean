import KWTop

noncomputable section
namespace Semaev
variable {K : Type*} [Field K] {m r n k : ℕ} {ι : Type*} [Fintype ι]

theorem linear_fall [CharP K 2] (ν : Fin k → K) (a c : K) (hr : 2 ≤ r)
    (hm : m = r+1) (b : Fin m) :
    LeDeg (m*r) (lin (block ν b) * descended ν a c m) := by
  have h := (leading_error ν a c hr hm).lin_mul (block ν b)
  have hp : 1 ≤ m*r := Nat.mul_pos (by omega) (by omega)
  rw [Nat.sub_add_cancel hp, mul_sub] at h
  suffices h' : LeDeg (m*r) (lin (block ν b) * leading ν c m r) by
    simpa only [sub_add_cancel] using h.add h'
  unfold leading
  rw [mul_smul_comm]
  apply LeDeg.smul
  let f := fun i : Fin m => lin (block ν i) ^ (2^r - 1)
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ b), ← mul_assoc]
  have he : lin (block ν b) * f b = lin (binFrob r (block ν b)) := by
    unfold f
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide)), lin_pow_two]
  rw [he]
  have hw := (LeDeg.lin (binFrob r (block ν b))).mul
    (prod_degree (r := r) (Finset.univ.erase b) f
      (fun i _ => leDeg_lin_pow _ _ _ hr (Nat.sub_le _ _)))
  rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin,
    Nat.sub_mul, one_mul] at hw
  have := Nat.le_mul_of_pos_left r (show 0 < m by omega)
  exact hw.mono (by omega)

variable [Algebra (ZMod 2) K]

theorem project_linear_product (E : Module.Basis (Fin n) (ZMod 2) K)
    (L : K →ₗ[ZMod 2] ZMod 2) (u : ι → K) (f : Functions ι K) :
    (fun x => L ((lin u * f) x)) =
      ∑ j : Fin n, lin (fun i => L (u i * E j)) * coordinates E f j := by
  funext x
  simp only [Finset.sum_apply, Pi.mul_apply, coordinates]
  have aux (j : Fin n) : L (lin u x * E j) = lin (fun i => L (u i * E j)) x := by
    simp only [lin, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp
  conv_lhs => rw [← E.sum_repr (f x)]
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul_comm, map_smul, aux, smul_eq_mul, mul_comm]
end Semaev
