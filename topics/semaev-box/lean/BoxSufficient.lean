import BoxStatement
import BoxAttain

namespace BoxShift

theorem sufficient {m D p H : ℕ} (hm : 2 ≤ m) (hD : 0 < D) (hp : 1 < p) (hH : 1 < H)
    {f : MvPolynomial (Fin m) ℤ} (hf : TopBox D f) (lt : H ^ capacity m D < p^2) :
    Passes D p H f := by
  obtain ⟨t,M,h,fit,ht,_,pos,det⟩ := det_gridMatrix_attain hm hD hp hH lt hf
  refine ⟨t,M,fun s i => s.val i - D*h s.val,fun s => h s.val,fun s => ht _ s.prop,?_,pos,det⟩
  intro s y hy
  apply (fit s.val s.prop).2
  intro i
  have lo := (fit s.val s.prop).1 i
  have := hy i
  dsimp only at this
  omega

theorem exceeds {m p H : ℕ} (hm : 2 ≤ m) (hp : 1 < p) (h : p ≤ H^m) :
    1 < H ∧ p^2 ≤ H ^ (2^(m-1)*m*(m+1)) := by
  have hH : 1 < H := by
    by_contra! le
    have hh := Nat.pow_le_pow_left le m
    simp only [one_pow] at hh
    omega
  refine ⟨hH,(Nat.pow_le_pow_left h 2).trans ?_⟩
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by omega : 0 < H)
  have e := Nat.mul_le_mul_right m (Nat.one_le_pow (m-1) 2 (by decide))
  rw [one_mul] at e
  exact Nat.mul_le_mul e (by omega)

end BoxShift
