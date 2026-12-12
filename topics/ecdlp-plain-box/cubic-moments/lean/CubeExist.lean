import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

namespace CubeExist

theorem sqrt_square_lt {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    p.sqrt * p.sqrt < p := by
  have h := Nat.sqrt_le p
  have hs := Nat.sqrt_lt_self (n := p) (by omega)
  by_contra! hn
  have he : p.sqrt * p.sqrt = p := by omega
  have hd : p ∣ p.sqrt * p.sqrt := by rw [he]
  have hpos : 0 < p.sqrt := by
    by_contra! hzero
    have hz : p.sqrt = 0 := by omega
    rw [hz] at he
    omega
  rcases (Fact.out : p.Prime).dvd_mul.mp hd with h | h <;>
    have := Nat.le_of_dvd hpos h <;> omega

private theorem primitive {p : ℕ} [Fact p.Prime] (hp : 3 < p) (hm : p % 3 = 1) :
    ∃ w : ZMod p, w ^ 3 = 1 ∧ w ≠ 1 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units]; omega
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) 3 hd
  have hpow : u ^ 3 = 1 := hu ▸ pow_orderOf_eq_one u
  refine ⟨u, ?_, ?_⟩
  · simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hpow
  · intro h
    have h1 : u = 1 := Units.ext h
    simp [h1] at hu

private theorem mixed {p : ℕ} [Fact p.Prime] {h x y : ℤ}
    (hs : h*h < (p:ℤ)) (hx : 0 ≤ x) (hxh : x ≤ h)
    (hy : y ≤ 0) (hyh : -h ≤ y) (hd : (p:ℤ) ∣ x^2+x*y+y^2) :
    x=0 ∧ y=0 := by
  have hpos : 0 ≤ x^2+x*y+y^2 := by nlinarith [sq_nonneg (x+y), sq_nonneg x, sq_nonneg y]
  have hmax : x^2+x*y+y^2 ≤ h*h := by
    rcases le_total x (-y) with hle | hle
    · nlinarith [mul_nonneg hx (show 0 ≤ -y-x by omega),
          mul_nonneg (show 0 ≤ h+y by omega) (show 0 ≤ h-y by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ -y by omega) (show 0 ≤ x+y by omega),
          mul_nonneg (show 0 ≤ h-x by omega) (show 0 ≤ h+x by omega)]
  have hz := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_of_nonneg hpos]; omega)
  constructor <;> nlinarith [sq_nonneg (x+y), sq_nonneg x, sq_nonneg y]

private theorem positive_pair {p : ℕ} [Fact p.Prime] {w : ZMod p} (hw : w^3=1) (hn : w≠1)
    {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (hxh : x ≤ (p.sqrt:ℤ))
    (hyh : y ≤ (p.sqrt:ℤ)) (hs : p.sqrt < p) (he : (x:ZMod p)=w*(y:ZMod p)) :
    ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ p.sqrt ∧ (a:ZMod p)^3=(b:ZMod p)^3 := by
  have hyz : (y:ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hz
    have hlt : |y| < (p:ℤ) := by rw [abs_of_pos hy]; exact lt_of_le_of_lt hyh (by exact_mod_cast hs)
    have := Int.eq_zero_of_abs_lt_dvd hd hlt
    omega
  have hne : x ≠ y := by
    rintro rfl
    have hprod : (w-1)*(x:ZMod p)=0 := by linear_combination -he
    rcases mul_eq_zero.mp hprod with ha|hb
    · exact hn (sub_eq_zero.mp ha)
    · exact hyz hb
  have hcube : (x:ZMod p)^3=(y:ZMod p)^3 := by rw [he,mul_pow,hw,one_mul]
  lift x to ℕ using (le_of_lt hx)
  lift y to ℕ using (le_of_lt hy)
  push_cast at hcube
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨x,y,by omega,by omega,by omega,hcube⟩
  · exact ⟨y,x,by omega,by omega,by omega,hcube.symm⟩

theorem exists_ordered {p : ℕ} [Fact p.Prime] (hp : 3 < p) (hm : p % 3 = 1) :
    ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ p.sqrt ∧ (a:ZMod p)^3=(b:ZMod p)^3 := by
  classical
  obtain ⟨w,hw,hw1⟩ := primitive hp hm
  have hwq : w^2+w+1=0 := by
    have : (w-1)*(w^2+w+1)=0 := by linear_combination hw
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hw1)
  let H := p.sqrt
  let F (z : Fin (H+1) × Fin (H+1)) : ZMod p :=
    ((z.1.val:ℕ):ZMod p) - w*((z.2.val:ℕ):ZMod p)
  have hc : Fintype.card (ZMod p) < Fintype.card (Fin (H+1) × Fin (H+1)) := by
    simpa [H, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt p
  obtain ⟨a,b,hab,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt F hc
  let x : ℤ := (a.1.val:ℤ) - b.1.val
  let y : ℤ := (a.2.val:ℤ) - b.2.val
  have xa := a.1.isLt
  have xb := b.1.isLt
  have ya := a.2.isLt
  have yb := b.2.isLt
  have hx : -(H:ℤ) ≤ x ∧ x ≤ (H:ℤ) := by dsimp [x]; omega
  have hy : -(H:ℤ) ≤ y ∧ y ≤ (H:ℤ) := by dsimp [y]; omega
  have hne : ¬(x=0 ∧ y=0) := by
    rintro ⟨h1,h2⟩
    apply hab
    apply Prod.ext <;> apply Fin.ext <;> dsimp [x,y] at * <;> omega
  have he : (x:ZMod p)=w*(y:ZMod p) := by
    dsimp [x,y]; push_cast; dsimp [F] at hf; linear_combination hf
  have hd : (p:ℤ) ∣ x^2+x*y+y^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [he]
    linear_combination (y:ZMod p)^2 * hwq
  have hs : (H:ℤ)*H < (p:ℤ) := by exact_mod_cast sqrt_square_lt hp
  have hlim := Nat.sqrt_lt_self (n:=p) (by omega)
  have bad : ¬ (0≤x ∧ y≤0) := fun ⟨h1,h2⟩ => hne (mixed hs h1 hx.2 h2 hy.1 hd)
  have bad' : ¬ (0≤y ∧ x≤0) := by
    rintro ⟨h1,h2⟩
    have hd' : (p:ℤ) ∣ y^2+y*x+x^2 := by convert hd using 1; ring
    have ⟨h₁,h₂⟩ := mixed hs h1 hy.2 h2 hx.1 hd'
    exact hne ⟨h₂,h₁⟩
  by_cases hxp : 0 < x
  · exact positive_pair hw hw1 hxp (by omega) hx.2 hy.2 hlim he
  · apply positive_pair (x := -x) (y := -y) hw hw1 (by omega) (by omega) (by dsimp [H] at *; omega) (by dsimp [H] at *; omega) hlim
    push_cast; rw [he]; ring

end CubeExist
