import GSum
import GContact
import GBoundary
import GQuadrature

/-!
# No premature contact

A moment that vanishes on a nonnegative grid polynomial F forces the
moment of XF to vanish if two degrees remain. Positive quadrature gives
the opposite conclusion in even degree by sampling the sum of two nodes.
-/

noncomputable section
namespace Threshold
open Polynomial

def GridRule (r : ℝ) (d k : ℕ) (w : Fin k → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
  ∀ f : ℝ[X], f.natDegree ≤ d → (∑ i, w i * (T r f).eval (i.val : ℝ)) = f.eval 0

lemma U_ne (r : ℝ) {F : ℝ[X]} (hne : F ≠ 0) : U r F ≠ 0 := by
  intro h
  exact hne (by rw [← T_U r F,h]; simp [T])

lemma Admissible.rule {r : ℝ} {d : ℕ} {F : ℝ[X]} (hr : 0 < r)
    (hL : Admissible r d) (hf : Contact r F) (hd : F.natDegree ≤ d) :
    ∃ (k : ℕ) (w : Fin k → ℝ), GridRule r F.natDegree k w := by
  have hgrid : ∀ i : ℕ, 0 ≤ (T r (U r F)).eval (i:ℝ) := by
    rw [T_U]
    exact hf.2.1
  have ht : ∀ f : ℝ[X], f.natDegree ≤ (U r F).natDegree →
      Grid (T r f) → 0 ≤ f.eval 0 := by
    intro f h hg
    rw [U_deg] at h
    simpa [moment0] using hL _ ((T_deg r f).le.trans (h.trans hd)) hg
  have h := grid_quadrature hr (U_ne r hf.1) hf.2.2 hgrid ht
  rw [U_deg] at h
  exact h

private lemma no_room {r : ℝ} {d : ℕ} {F : ℝ[X]} (hL : Admissible r d)
    (hF : Contact r F) (hp : 0 < moment0 r (X * F)) :
    d < F.natDegree + 2 := by
  by_contra! h
  let a := (moment0 r (X * (X * F)) + 1) / (2 * moment0 r (X * F))
  have h1 : (X * F).natDegree ≤ F.natDegree + 1 := (natDegree_X_mul hF.1).le
  have h2 : (X * (X * F)).natDegree ≤ d := by
    rw [natDegree_X_mul (mul_ne_zero X_ne_zero hF.1)]
    omega
  let P := X * (X * F) - C (2*a) * (X * F) + C (a^2) * F
  have hdeg : P.natDegree ≤ d := by
    apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_sub_le _ _).trans (max_le h2
      ((natDegree_C_mul_le _ _).trans ?_))) ((natDegree_C_mul_le _ _).trans ?_) <;> omega
  have hgrid : Grid P := by
    intro i
    simp only [P,eval_add,eval_sub,eval_mul,eval_C,eval_X]
    linarith [mul_nonneg (sq_nonneg ((i:ℝ)-a)) (hF.2.1 i)]
  have H := hL _ hdeg hgrid
  have ha : 2*a*moment0 r (X*F) = moment0 r (X * (X * F)) + 1 := by
    rw [mul_assoc, mul_comm a, ← mul_assoc, mul_comm]
    exact div_mul_cancel₀ _ (mul_pos zero_lt_two hp).ne'
  have hz := hF.2.2
  simp only [P, moment0, U_add, U_sub, U_const_mul, eval_add, eval_sub, eval_mul, eval_C] at H ha hz
  rw [hz] at H
  linarith


/-- The unscaled grid and its first contact, before excluding low degrees. -/
lemma initial_grid {d : ℕ} (hd : 2 ≤ d) :
    ∃ r : ℝ, 0 < r ∧ Admissible r d ∧ ∃ F : ℝ[X], Contact r F ∧ F.natDegree ≤ d := by
  obtain ⟨r,hr,hL,q,hn,hq,hg,hz⟩ := grid_boundary hd (grid_half zero_lt_one)
  refine ⟨r,hr,?_,T r q,⟨T_ne r hn,hg,by simp [moment0,hz]⟩,(T_deg r q).le.trans hq⟩
  intro F hf h
  exact hL (U r F) ((U_deg r F).le.trans hf) (by rw [T_U]; exact h)

/-- A single set of data to be used for both classes of time integrators. -/
structure SharpGrid (r : ℝ) (d k : ℕ) (w : Fin k → ℝ) (H : ℝ[X]) : Prop where
  positive : 0 < r
  admissible : Admissible r d
  contact : Contact r (X * H)
  degree : (X * H).natDegree = d
  minimal : ∀ G : ℝ[X], Contact r G → d ≤ G.natDegree
  rule : GridRule r d k w

theorem sharp_grid {d : ℕ} (hd : 2 ≤ d) (he : Even d) :
    ∃ (r : ℝ) (k : ℕ) (w : Fin k → ℝ) (H : ℝ[X]), SharpGrid r d k w H := by
  obtain ⟨r,hr,hL,hex⟩ := initial_grid hd
  obtain ⟨H,hF,hf,hev,hmin⟩ := first_contact hr hL hex
  obtain ⟨k,w,hw⟩ := hL.rule hr hF hf
  have hp := double_pos hr hev w hw.1 hw.2.1 hw.2.2 hF.1 le_rfl hF.2.1
  have hlt := no_room hL hF (by rw [moment_X_mul]; exact mul_pos (inv_pos.mpr hr) hp)
  have hdeg : (X * H).natDegree = d := by
    rw [Nat.even_iff] at hev he
    omega
  rw [hdeg] at hw hmin
  exact ⟨r,k,w,H,hr,hL,hF,hdeg,hmin,hw⟩

end Threshold
