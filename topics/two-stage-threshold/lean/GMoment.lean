import GCross

/-!
# The grid moment functional

On polynomials the differentiation operator is locally nilpotent. Inverting
T = 1 − D/r therefore takes only a finite recursion. Its inverse U is the
same on all degree cutoffs. Translation commutes with both T and U.
-/

noncomputable section
namespace Threshold
open Polynomial

lemma T_injective (r : ℝ) : Function.Injective (T r) := by
  intro p q h
  by_contra hn
  exact T_ne r (sub_ne_zero.mpr hn) (by rw [T_sub,h,sub_self])

private theorem preimage_T (r : ℝ) (q : ℝ[X]) : ∃ p : ℝ[X], T r p = q := by
  by_cases hz : q.natDegree = 0
  · exact ⟨q, by simp [T,derivative_of_natDegree_zero hz]⟩
  have hdeg := natDegree_derivative_lt hz
  obtain ⟨p,hp⟩ := preimage_T r (derivative q)
  refine ⟨q + C r⁻¹ * p, ?_⟩
  rw [T_add,T_const_mul,hp,T,sub_add_cancel]
termination_by q.natDegree

def U (r : ℝ) (q : ℝ[X]) : ℝ[X] := (preimage_T r q).choose

def moment0 (r : ℝ) (q : ℝ[X]) : ℝ := (U r q).eval 0

@[simp] lemma T_U (r : ℝ) (q : ℝ[X]) : T r (U r q) = q := (preimage_T r q).choose_spec

@[simp] lemma U_T (r : ℝ) (q : ℝ[X]) : U r (T r q) = q := T_injective r (T_U _ _)

@[simp] lemma U_deg (r : ℝ) (q : ℝ[X]) : (U r q).natDegree = q.natDegree := by
  rw [← T_deg r (U r q),T_U]

lemma U_add (r : ℝ) (p q : ℝ[X]) : U r (p+q) = U r p + U r q :=
  T_injective r (by rw [T_add,T_U,T_U,T_U])

lemma U_sub (r : ℝ) (p q : ℝ[X]) : U r (p-q) = U r p - U r q :=
  T_injective r (by rw [T_sub,T_U,T_U,T_U])

lemma U_const_mul (r c : ℝ) (q : ℝ[X]) : U r (C c * q) = C c * U r q :=
  T_injective r (by rw [T_const_mul,T_U,T_U])

lemma U_X_mul (r : ℝ) (q : ℝ[X]) :
    U r (X * q) = X * U r q + C r⁻¹ * U r (U r q) := by
  apply T_injective r
  have h := T_linear r 0 (U r q)
  rw [map_zero,sub_zero,T_U] at h
  rw [T_U,T_add,h,T_const_mul,T_U,sub_add_cancel]

lemma moment_X_mul (r : ℝ) (q : ℝ[X]) :
    moment0 r (X * q) = r⁻¹ * (U r (U r q)).eval 0 := by
  simp [moment0,U_X_mul]

lemma T_translate (r a : ℝ) (q : ℝ[X]) :
    T r (q.comp (X + C a)) = (T r q).comp (X + C a) := by
  simp [T,derivative_comp,sub_comp,mul_comp]

lemma U_translate (r a : ℝ) (q : ℝ[X]) :
    U r (q.comp (X + C a)) = (U r q).comp (X + C a) :=
  T_injective r (by rw [T_U,T_translate,T_U])

lemma moment_translate (r a : ℝ) (q : ℝ[X]) :
    moment0 r (q.comp (X + C a)) = (U r q).eval a := by
  simp [moment0,U_translate,eval_comp]

lemma shift_degree (a : ℝ) (q : ℝ[X]) :
    (q.comp (X + C a)).natDegree ≤ q.natDegree := by
  have h := natDegree_comp_le (p := q) (q := X + C a)
  simpa using h

def Grid (F : ℝ[X]) : Prop := ∀ i : ℕ, 0 ≤ F.eval (i:ℝ)

def Admissible (r : ℝ) (d : ℕ) : Prop :=
  ∀ F : ℝ[X], F.natDegree ≤ d → Grid F → 0 ≤ moment0 r F

def Contact (r : ℝ) (F : ℝ[X]) : Prop :=
  F ≠ 0 ∧ Grid F ∧ moment0 r F = 0

lemma Admissible.shift {r : ℝ} {d : ℕ} (hL : Admissible r d)
    {F : ℝ[X]} (hd : F.natDegree ≤ d) (hg : Grid F) : Grid (U r F) := by
  intro i
  rw [← moment_translate]
  refine hL _ ((shift_degree _ _).trans hd) fun j => ?_
  simpa [eval_comp] using hg (j+i)

end Threshold
