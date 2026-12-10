import FiveEval
import FivePropagate
import Mathlib.Tactic.FieldSimp

namespace Five.Packed
open Ladder
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

structure Patch where
  w : ℕ
  k : ℕ
  lo : ℤ
  ld : ℤ
  hi : ℤ
  hd : ℤ
  R : Co
  S : Co

def p₁ : Patch := ⟨4800,2,0,1,1,16,[0,1280],[0,192]⟩
def p₂ : Patch := ⟨5240,2,1,16,3,1,[],[0,0,0,480000]⟩
def p₃ : Patch := ⟨4520,2,3,1,8,1,[],[0,0,0,480000]⟩
def p₄ : Patch := ⟨3700,1,8,1,108,1,[0,128],[0,0,0,0,8]⟩

namespace Patch
variable (p : Patch)
def u := C p.hi + C p.lo * Y (base p.w)
def v := C p.hd + C p.ld * Y (base p.w)
def rc := hom p.u p.v (2*p.k) p.R
def sc := hom p.u p.v (2*(2*p.k)) p.S
noncomputable def r (x : ℝ) := ev x p.R / 16
noncomputable def s (x : ℝ) := ev x p.S / 16

def testD (n : ℕ) : Bool :=
  let a := det p.u p.v n
  let h := if n < 7+2*p.k then a else
    C 16*a - p.rc*det p.u p.v (n-p.k) - p.sc*det p.u p.v (n-2*p.k)
  pos p.w (2*n+3) h

structure Valid (x : ℝ) : Prop where
  kpos : p.k=1 ∨ p.k=2
  den : 0 < p.hd ∧ 0 < p.ld
  low : p.lo < x*p.ld
  high : x*p.hd ≤ p.hi
  rd : p.R.length ≤ 2*p.k+1
  sd : p.S.length ≤ 2*(2*p.k)+1
  rp : 0 ≤ p.r x
  sp : 0 ≤ p.s x

variable {p} {x : ℝ}
theorem Valid.codes (h : p.Valid x) :
    ∃ y z : ℝ, 0 ≤ y ∧ 0 < z ∧ Rep (base p.w) y p.u (x*z) ∧ Rep (base p.w) y p.v z ∧
      Rep (base p.w) y p.rc (16*p.r x*z^(2*p.k)) ∧ Rep (base p.w) y p.sc (16*p.s x*z^(2*(2*p.k))) := by
  let y := (p.hi-x*p.hd)/(x*p.ld-p.lo)
  let z := (p.hd:ℝ)+p.ld*y
  have ht := sub_pos.mpr h.low
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr h.high) ht.le
  have hz : 0 < z := add_pos_of_pos_of_nonneg (Int.cast_pos.mpr h.den.1)
    (mul_nonneg (Int.cast_pos.mpr h.den.2).le hy)
  have hu : Rep (base p.w) y p.u (x*z) := by
    have eq : (p.hi:ℝ) + p.lo*y = x*z := by
      have hh : y * (x*p.ld-p.lo) = p.hi-x*p.hd := div_mul_cancel₀ _ ht.ne'
      unfold z
      linarith
    rw [← eq]
    exact (repC _ _ _).add ((repC _ _ _).mul (repY _ _))
  have hv : Rep (base p.w) y p.v z := (repC _ _ _).add ((repC _ _ _).mul (repY _ _))
  refine ⟨y,z,hy,hz,hu,hv,?_,?_⟩
  · rw [show 16*p.r x = ev x p.R by unfold r; ring]
    exact repHom hu hv _ _ h.rd
  · rw [show 16*p.s x = ev x p.S by unfold s; ring]
    exact repHom hu hv _ _ h.sd

theorem initialPos {f : ℕ → ℝ} (hf : Rows x f) (h : p.Valid x)
    (n : ℕ) (ok : p.testD n) :
    if n < 7+2*p.k then 0 < D f n else 0 < difference (D f) p.k (p.r x) (p.s x) n := by
  obtain ⟨y,z,hy,hz,hu,hv,hr,hs⟩ := h.codes
  have hd := repDet hu hv hf
  simp only [testD] at ok
  split
  · rename_i hn
    rw [if_pos hn] at ok
    exact pos_of_mul_pos_left ((hd n).positive hy ok) (by positivity)
  · rename_i hn
    rw [if_neg hn] at ok
    have he := ((((repC (base p.w) y 16).mul (hd n)).sub (hr.mul (hd (n-p.k)))).sub
      (hs.mul (hd (n-2*p.k)))).positive hy ok
    push_cast at he
    have h1 : z^(2*p.k) * z^(2*(n-p.k)+2) = z^(2*n+2) := by rw [← pow_add]; congr 1; omega
    have h2 : z^(2*(2*p.k)) * z^(2*(n-2*p.k)+2) = z^(2*n+2) := by rw [← pow_add]; congr 1; omega
    suffices 0 < 16 * difference (D f) p.k (p.r x) (p.s x) n * z^(2*n+2) from
      pos_of_mul_pos_right (pos_of_mul_pos_left this (by positivity)) (by norm_num)
    unfold difference
    rw [show 16 * (D f n - p.r x * D f (n-p.k) - p.s x * D f (n-2*p.k)) * z^(2*n+2) =
      16 * (D f n * z^(2*n+2)) - 16*p.r x*D f (n-p.k)*z^(2*n+2) -
        16*p.s x*D f (n-2*p.k)*z^(2*n+2) by ring]
    rw [show 16*p.r x*D f (n-p.k)*z^(2*n+2) =
      16*p.r x*z^(2*p.k)*(D f (n-p.k)*z^(2*(n-p.k)+2)) by rw [← h1]; ring,
      show 16*p.s x*D f (n-2*p.k)*z^(2*n+2) =
      16*p.s x*z^(2*(2*p.k))*(D f (n-2*p.k)*z^(2*(n-2*p.k)+2)) by rw [← h2]; ring]
    exact he
end Patch
end Five.Packed
