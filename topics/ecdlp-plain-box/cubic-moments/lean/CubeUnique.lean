import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Sqrt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CubeUnique

variable {p : ℕ} [Fact p.Prime]

private theorem eq_of_cast_eq {a b : ℕ} (ha : a < p) (hb : b < p)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hv := congrArg ZMod.val h
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hv

private theorem quadratic_cast_zero {x y : ℕ}
    (hx : 1 ≤ x) (hxy : x < y) (hy : y ≤ Nat.sqrt p)
    (h : (x : ZMod p)^3 = (y : ZMod p)^3) :
    (x : ZMod p)^2 + (x : ZMod p) * (y : ZMod p) + (y : ZMod p)^2 = 0 := by
  have hyy := Nat.le_sqrt.mp hy
  have hypos : 0 < y := by omega
  have hyle : y < p := by
    have hm : y < y * y := by
      simpa using Nat.mul_lt_mul_of_pos_right (show 1 < y by omega) hypos
    omega
  have hne : (x : ZMod p) ≠ (y : ZMod p) := by
    intro he
    exact (ne_of_lt hxy) (eq_of_cast_eq (hxy.trans hyle) hyle he)
  apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hne)
  linear_combination h

theorem quadratic_eq_prime (hp3 : p % 3 = 1) {x y : ℕ}
    (hx : 1 ≤ x) (hxy : x < y) (hy : y ≤ Nat.sqrt p)
    (h : (x : ZMod p)^3 = (y : ZMod p)^3) :
    x ^ 2 + x * y + y ^ 2 = p := by
  have hzero : ((x ^ 2 + x * y + y ^ 2 : ℕ) : ZMod p) = 0 := by
    push_cast
    exact quadratic_cast_zero hx hxy hy h
  have hd := (ZMod.natCast_eq_zero_iff (x ^ 2 + x * y + y ^ 2) p).mp hzero
  obtain ⟨k, hk⟩ := hd
  have hyy := Nat.le_sqrt.mp hy
  have hypos : 0 < y := by omega
  have hxyprod := Nat.mul_lt_mul_of_pos_right hxy hypos
  have hxx := Nat.mul_le_mul (Nat.le_of_lt hxy) (Nat.le_of_lt hxy)
  have hbound : x ^ 2 + x * y + y ^ 2 < 3 * p := by
    simp only [pow_two]
    omega
  have hQ : 0 < x ^ 2 + x * y + y ^ 2 := by
    have hy2 := Nat.mul_pos hypos hypos
    simpa [pow_two] using (show 0 < x * x + x * y + y * y from by omega)
  have hkpos : 0 < k := by
    by_contra hn
    have he : k = 0 := by omega
    simp [he] at hk
    omega
  have hklt : k < 3 := by
    by_contra hn
    have hm := Nat.mul_le_mul_left p (show 3 ≤ k from by omega)
    rw [Nat.mul_comm p 3] at hm
    omega
  have hpCast : (p : ZMod 3) = 1 := by
    apply (ZMod.natCast_eq_natCast_iff p 1 3).mpr
    exact hp3
  have ha : ∀ a b : ZMod 3, a ^ 2 + a * b + b ^ 2 ≠ 2 := by decide
  have hkne : k ≠ 2 := by
    intro he
    have hz := congrArg (fun n : ℕ => (n : ZMod 3)) hk
    push_cast at hz
    rw [hpCast, he] at hz
    exact ha _ _ (by simpa using hz)
  have hkone : k = 1 := by omega
  simpa [hkone] using hk

theorem ordered_collision_unique (hp : 3 < p) (hp3 : p % 3 = 1)
    {x y u v : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hy : y ≤ Nat.sqrt p)
    (hu : 1 ≤ u) (huv : u < v) (hv : v ≤ Nat.sqrt p)
    (hxycube : (x : ZMod p)^3 = (y : ZMod p)^3)
    (huvcube : (u : ZMod p)^3 = (v : ZMod p)^3) : x = u ∧ y = v := by
  have hNormXY := quadratic_eq_prime hp3 hx hxy hy hxycube
  have hNormUV := quadratic_eq_prime hp3 hu huv hv huvcube
  have hqxy := quadratic_cast_zero hx hxy hy hxycube
  have hquv := quadratic_cast_zero hu huv hv huvcube
  have hprod :
      ((x : ZMod p) * v - (y : ZMod p) * u) *
        ((x : ZMod p) * u - (y : ZMod p) * v) = 0 := by
    linear_combination ((u : ZMod p) * v) * hqxy - ((x : ZMod p) * y) * hquv
  have hyv := Nat.mul_le_mul hy hv |>.trans (Nat.sqrt_le p)
  have hxu_yv : x * u < y * v :=
    (Nat.mul_le_mul_left x (Nat.le_of_lt huv)).trans_lt
      (Nat.mul_lt_mul_of_pos_right hxy (by omega))
  have hcast : (x : ZMod p) * v = (y : ZMod p) * u := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp hprod).resolve_right
    intro h
    have hsmall : x * u < p := hxu_yv.trans_le hyv
    have hnat : ((x * u : ℕ) : ZMod p) = ((y * v : ℕ) : ZMod p) := by
      push_cast
      exact sub_eq_zero.mp h
    obtain he | hlt := hyv.eq_or_lt
    · have hzero : ((x * u : ℕ) : ZMod p) = 0 := by
        rw [hnat, he, ZMod.natCast_self]
      have hxu0 : x * u = 0 := eq_of_cast_eq hsmall (lt_trans (by decide : 0 < 3) hp) (by simpa using hzero)
      exact (Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))) hxu0
    · exact (Nat.ne_of_lt hxu_yv) (eq_of_cast_eq hsmall hlt hnat)
  have hxvlt : x * v < p := (Nat.mul_lt_mul_of_pos_right hxy (by omega)).trans_le hyv
  have hyult : y * u < p := (Nat.mul_lt_mul_of_pos_left huv (by omega)).trans_le hyv
  have heq : x * v = y * u := eq_of_cast_eq hxvlt hyult (by push_cast; exact hcast)
  have hproportional :
      x ^ 2 * (u ^ 2 + u * v + v ^ 2) = u ^ 2 * (x ^ 2 + x * y + y ^ 2) := calc
    _ = (x * u) ^ 2 + (x * u) * (x * v) + (x * v) ^ 2 := by ring
    _ = _ := by rw [heq]; ring
  rw [hNormXY, hNormUV] at hproportional
  have hsq : x ^ 2 = u ^ 2 := mul_right_cancel₀ (by omega : p ≠ 0) hproportional
  have hxu : x = u := by
    obtain hlt | he | hgt := lt_trichotomy x u
    · have hm := (Nat.mul_lt_mul_of_pos_right hlt (show 0 < u by omega))
      have hn := Nat.mul_le_mul_left x (Nat.le_of_lt hlt)
      simp only [pow_two] at hsq
      omega
    · exact he
    · have hm := (Nat.mul_lt_mul_of_pos_right hgt (show 0 < x by omega))
      have hn := Nat.mul_le_mul_left u (Nat.le_of_lt hgt)
      simp only [pow_two] at hsq
      omega
  subst u
  exact ⟨rfl, (mul_left_cancel₀ (by omega : x ≠ 0) (by simpa [Nat.mul_comm y x] using heq)).symm⟩

/-- The cube map is injective when the field size is two modulo three. -/
theorem cube_injective_of_mod_three (hp3 : p % 3 = 2) :
    Function.Injective (fun x : ZMod p => x ^ 3) := by
  intro x y hcube
  change x ^ 3 = y ^ 3 at hcube
  have hexp : 3 * (p / 3 + 1) = p + 1 := by
    have h := Nat.mod_add_div p 3
    omega
  have hsq : x ^ 2 = y ^ 2 := by
    have h := congrArg (fun a : ZMod p => a ^ (p / 3 + 1)) hcube
    rw [← pow_mul, ← pow_mul, hexp, pow_succ, pow_succ,
      ZMod.pow_card, ZMod.pow_card] at h
    simpa [pow_two] using h
  by_cases hx : x ^ 2 = 0
  · have hx0 : x = 0 := by
      by_contra h
      exact pow_ne_zero 2 h hx
    have hy0 : y = 0 := by
      by_contra h
      exact pow_ne_zero 2 h (hsq.symm.trans hx)
    exact hx0.trans hy0.symm
  · apply mul_left_cancel₀ hx
    rw [← pow_succ, hsq, ← pow_succ]
    exact hcube

theorem no_ordered_collision_of_mod_three (hp3 : p % 3 = 2)
    {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hy : y ≤ Nat.sqrt p) :
    (x : ZMod p) ^ 3 ≠ (y : ZMod p) ^ 3 := by
  intro h
  have hm : y < y * y := by
    simpa using Nat.mul_lt_mul_of_pos_right (show 1 < y by omega) (show 0 < y by omega)
  have hyle := hm.trans_le (Nat.le_sqrt.mp hy)
  exact (ne_of_lt hxy)
    (eq_of_cast_eq (hxy.trans hyle) hyle (cube_injective_of_mod_three hp3 h))

end CubeUnique

#print axioms CubeUnique.ordered_collision_unique
#print axioms CubeUnique.quadratic_eq_prime
#print axioms CubeUnique.no_ordered_collision_of_mod_three
