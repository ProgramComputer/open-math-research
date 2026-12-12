import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic

namespace PrimeCorrelation

variable {F : Type*} [Field F]

def conicEquiv (h₂ : (2 : F) ≠ 0) {d : F} (hd : d ≠ 0) :
    {z : F × F // z.1 ^ 2 - z.2 ^ 2 = d} ≃ {a : F // a ≠ 0} where
  toFun z := ⟨z.1.1 - z.1.2, by
    intro hz
    have he := z.2
    rw [sub_eq_zero.mp hz, sub_self] at he
    exact hd he.symm⟩
  invFun a := ⟨((a.1 + d / a.1) / 2, (d / a.1 - a.1) / 2), by
    dsimp
    field_simp [a.2, h₂]
    ring⟩
  left_inv z := by
    have hz := z.2
    have ha : z.1.1 - z.1.2 ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h, sub_self] at hz
      exact hd hz.symm
    have hsum : d / (z.1.1 - z.1.2) = z.1.1 + z.1.2 := by
      apply (div_eq_iff ha).mpr
      refine hz.symm.trans ?_
      ring
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> rw [hsum] <;> field_simp [h₂] <;> ring
  right_inv a := by
    apply Subtype.ext
    dsimp
    field_simp [h₂, a.2]
    ring


open scoped BigOperators

private theorem sum_square_sub [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (h₂ : (2 : F) ≠ 0) {d : F} (hd : d ≠ 0) :
    (∑ x : F, quadraticChar F (x ^ 2 - d)) = -1 := by
  classical
  let e : (Σ x : F, {y : F // y ^ 2 = x ^ 2 - d}) ≃
      {z : F × F // z.1 ^ 2 - z.2 ^ 2 = d} :=
    { toFun := fun ⟨x, y⟩ => ⟨(x, y.1), by dsimp; rw [y.2]; ring⟩
      invFun := fun z => ⟨z.1.1, ⟨z.1.2, by
        have hz := z.2
        exact eq_sub_iff_add_eq.mpr (by linear_combination -hz)⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hcard := Fintype.card_congr (e.trans (conicEquiv h₂ hd))
  rw [Fintype.card_sigma, Fintype.card_subtype_compl (fun a : F => a = 0)] at hcard
  simp only [Fintype.card_unique] at hcard
  have hcardZ := congrArg (fun n : ℕ => (n : ℤ)) hcard
  push_cast [Fintype.card_pos (α := F)] at hcardZ
  have hl (x : F) : (Fintype.card {y : F // y ^ 2 = x ^ 2 - d} : ℤ) =
      quadraticChar F (x ^ 2 - d) + 1 := by
    have h := quadraticChar_card_sqrts hchar (x ^ 2 - d)
    rw [Set.toFinset_card] at h
    convert h using 2 <;> exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)
  simp_rw [hl, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hcardZ
  omega


theorem zmod_autocorrelation {p : ℕ} [Fact p.Prime] (hp : 2 < p) (u v : ZMod p) :
    (∑ b : ZMod p, quadraticChar (ZMod p) (u + b) * quadraticChar (ZMod p) (v + b)) =
      if u = v then (p : ℤ) - 1 else -1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h₂ : (2 : ZMod p) ≠ 0 := by
    change ¬ ((2 : ℕ) : ZMod p) = 0
    rw [ZMod.natCast_eq_zero_iff]
    exact fun h => (not_lt_of_ge (Nat.le_of_dvd (by decide) h)) hp
  by_cases huv : u = v
  · subst v
    rw [show (∑ b : ZMod p, quadraticChar (ZMod p) (u + b) *
        quadraticChar (ZMod p) (u + b)) =
        ∑ x : ZMod p, quadraticChar (ZMod p) x ^ 2 by
      simp_rw [← pow_two]
      exact Equiv.sum_comp (Equiv.addLeft u) (fun x => quadraticChar (ZMod p) x ^ 2)]
    have hx (x : ZMod p) : quadraticChar (ZMod p) x ^ 2 =
        if x = 0 then 0 else 1 := by
      by_cases h : x = 0
      · simp [h]
      · rw [if_neg h, quadraticChar_sq_one h]
    simp_rw [hx, show (fun x : ZMod p => if x = 0 then (0 : ℤ) else 1) =
        fun x => 1 - if x = 0 then 1 else 0 by
      funext x; split <;> simp]
    simp [Finset.sum_sub_distrib, ZMod.card]
  · rw [if_neg huv]
    let m := (u + v) / 2
    let a := (u - v) / 2
    have ha : a ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero (sub_ne_zero.mpr huv) h₂)
    calc
      _ = ∑ b : ZMod p, quadraticChar (ZMod p) ((m + b) ^ 2 - a ^ 2) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [← map_mul]
        congr 1
        dsimp [m, a]
        field_simp [h₂]
        ring
      _ = ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 2 - a ^ 2) :=
        Equiv.sum_comp (Equiv.addLeft m) (fun x => quadraticChar (ZMod p) (x ^ 2 - a ^ 2))
      _ = -1 := sum_square_sub hchar h₂ ha

end PrimeCorrelation
