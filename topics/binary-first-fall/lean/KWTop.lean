import KWStatement
import Powers
import FoldMap
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section
namespace Semaev
variable {ι K : Type*} [Fintype ι] [Field K] {m r k : ℕ}

def filtered (ι K : Type*) [Fintype ι] [Field K] (d : ℕ) : Submodule K (Functions ι K) where
  carrier := {f | LeDeg d f}
  zero_mem' := LeDeg.zero _
  add_mem' := fun hf hg => LeDeg.add hf hg
  smul_mem' := fun c _ hf => LeDeg.smul c hf

lemma prod_degree {σ : Type*} (s : Finset σ) (f : σ → Functions ι K)
    (h : ∀ b ∈ s, LeDeg r (f b)) : LeDeg (s.card * r) (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact LeDeg.const _ 1
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact (h a (by simp)).mul (ih fun b hb => h b (by simp [hb]))

variable [CharP K 2]

theorem monomial_lower (ν : Fin k → K) (c : K) (e : Fin m → ℕ) (j : ℕ)
    (hr : 2 ≤ r) (he : ∀ b, e b ≤ 2^r) (b : Fin m) (hb : e b ≠ 2^r-1) :
    LeDeg (m*r-1) (monomial ν c m e j) := by
  unfold monomial
  apply LeDeg.smul
  let f := fun i : Fin m => lin (block ν i) ^ e i
  rw [← Finset.prod_erase_mul Finset.univ f (Finset.mem_univ b)]
  have h := (prod_degree (r := r) (Finset.univ.erase b) f
    (fun i _ => leDeg_lin_pow _ _ _ hr (he i))).mul
    (leDeg_lin_pow_of_ne (block ν b) _ _ hr (he b) hb)
  rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin,
    Nat.sub_mul, one_mul] at h
  have := Nat.le_mul_of_pos_left r (show 0 < m by have := b.isLt; omega)
  exact h.mono (by omega)

def leading (ν : Fin k → K) (c : K) (m r : ℕ) : Functions (Input m k) K :=
  c • ∏ b : Fin m, lin (block ν b) ^ (2^r - 1)

theorem leading_error (ν : Fin k → K) (a c : K) (hr : 2 ≤ r) (hm : m = r+1) :
    LeDeg (m*r-1) (descended ν a c m - leading ν c m r) := by
  let S := filtered (Input m k) K (m*r-1)
  change descended ν a c m - leading ν c m r ∈ S
  rw [← Submodule.Quotient.eq S, ← Submodule.mkQ_apply, ← Submodule.mkQ_apply,
    descended, map_fold, fold_corner a m (by omega)]
  · rw [show m - 1 = r by omega]
    have h : S.mkQ (monomial ν c m (fun _ => 2^r) 0) = 0 := by
      apply (Submodule.Quotient.mk_eq_zero S).mpr
      refine monomial_lower ν c _ _ hr (fun _ => le_rfl) ⟨0, by omega⟩ ?_
      have := Nat.one_le_pow r 2 (by decide)
      dsimp; omega
    rw [h, zero_add]
    simp only [monomial, pow_one, leading]
  · intro e j he _
    rw [show m - 1 = r by omega] at he
    obtain ⟨he,b,hb⟩ := he
    exact (Submodule.Quotient.mk_eq_zero S).mpr (monomial_lower ν c e j hr he b (by omega))

theorem descended_degree (ν : Fin k → K) (a c : K) (hr : 2 ≤ r) (hm : m = r+1) :
    LeDeg (m*r) (descended ν a c m) := by
  have h := prod_degree (r := r) Finset.univ
    (fun b : Fin m => lin (block ν b) ^ (2^r - 1))
    (fun b _ => leDeg_lin_pow _ _ _ hr (Nat.sub_le _ _))
  rw [Finset.card_univ, Fintype.card_fin] at h
  have hp : LeDeg (m*r) (leading ν c m r) := h.smul c
  simpa only [sub_add_cancel] using
    ((leading_error ν a c hr hm).mono (Nat.sub_le _ _)).add hp
end Semaev
