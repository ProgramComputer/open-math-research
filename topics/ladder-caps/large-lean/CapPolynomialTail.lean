import CapTelescope
noncomputable section
namespace CapSum
open Polynomial
abbrev D := MarkedAggregate.den (X : ℝ[X])
abbrev d := MarkedAggregate.den (1 : ℝ[X])
abbrev K := (resolventScale : ℝ[X])
abbrev N := MarkedAggregate.tailNum (X : ℝ[X])

def cut (p : ℝ[X]) : ℝ[X] := p /ₘ (X - C 1)

theorem cut_law (p : ℝ[X]) : (1-X)*cut p = C (p.eval 1) - p := by
  have h := p.modByMonic_add_div (X-C 1)
  rw [modByMonic_X_sub_C_eq_C_eval] at h
  simp only [map_one] at h
  simp only [cut,map_one]
  linear_combination -h

theorem cut_coeff (p : ℝ[X]) (k : ℕ) :
    (cut p).coeff k = p.eval 1 - ∑ j ∈ Finset.range (k+1), p.coeff j := by
  have hl := cut_law p
  rw [sub_mul,one_mul] at hl
  induction k with
  | zero =>
    have he := congrArg (fun a : ℝ[X] => a.coeff 0) hl
    simpa [coeff_sub, coeff_X_mul_zero] using he
  | succ k ih =>
    have he := congrArg (fun a : ℝ[X] => a.coeff (k+1)) hl
    simp only [coeff_sub,coeff_X_mul,coeff_C_succ,zero_sub] at he
    rw [Finset.sum_range_succ]
    linarith

def residue (p : ℝ[X]) := d*cut p - C (p.eval 1)*cut D

private theorem D_one : C (D.eval 1) = d := by
  norm_num [MarkedAggregate.den]
  exact map_natCast (C : ℝ →+* ℝ[X]) 200794
private theorem X_ne : (1-X : ℝ[X]) ≠ 0 := by
  intro he
  have := congrArg (eval (0:ℝ)) he
  norm_num at this

theorem residue_eq (p : ℝ[X]) : (1-X)*residue p = D*C (p.eval 1)-d*p := by
  unfold residue
  linear_combination d*(cut_law p) - C (p.eval 1)*(cut_law D) - C (p.eval 1)*D_one

private theorem local_eval (n : ℕ) :
    23*C ((Z n).eval 1) = C ((Z (n+1)).eval 1) + K*d*C ((out n).eval 1) := by
  have he := congrArg (fun p : ℝ[X] => (C (p.eval 1) : ℝ[X])) (Z_step n)
  simp [MarkedAggregate.den] at he ⊢
  rw [show (C (23:ℝ) : ℝ[X]) = 23 by exact map_natCast _ 23] at he
  rw [show (C (2:ℝ) : ℝ[X]) = 2 by exact map_natCast _ 2] at he
  rw [show (C (44:ℝ) : ℝ[X]) = 44 by exact map_natCast _ 44] at he
  rw [show (C (437:ℝ) : ℝ[X]) = 437 by exact map_natCast _ 437] at he
  rw [show (C (1495:ℝ) : ℝ[X]) = 1495 by exact map_natCast _ 1495] at he
  rw [show (C (8993:ℝ) : ℝ[X]) = 8993 by exact map_natCast _ 8993] at he
  rw [show (C (47610:ℝ) : ℝ[X]) = 47610 by exact map_natCast _ 47610] at he
  rw [show (C (24334:ℝ) : ℝ[X]) = 24334 by exact map_natCast _ 24334] at he
  rw [show (C (279841:ℝ) : ℝ[X]) = 279841 by exact map_natCast _ 279841] at he
  exact he

theorem residue_step (n : ℕ) :
    K*d*D*cut (out n) = 23*residue (Z n)-residue (Z (n+1)) := by
  apply mul_left_cancel₀ X_ne
  linear_combination K*d*D*(cut_law (out n)) -
    D*(local_eval n) + d*(Z_step n) -
    23*(residue_eq (Z n)) + residue_eq (Z (n+1))

private theorem initial_eval :
    C ((Z 0).eval 1) = initialPotential (1 : ℝ[X]) := by
  rw [Z_zero,initial_value,initial_value]
  norm_num
  exact map_natCast (C : ℝ →+* ℝ[X]) 64258601378895

theorem residue_zero : 1022062472 * residue (Z 0) = K*d*N := by
  apply mul_left_cancel₀ X_ne
  have h := residue_eq (Z 0)
  rw [initial_eval, Z_zero] at h
  rw [Z_zero]
  linear_combination 1022062472*h + initial_tail (X : ℝ[X])

#print axioms residue_step
#print axioms residue_zero
end CapSum
