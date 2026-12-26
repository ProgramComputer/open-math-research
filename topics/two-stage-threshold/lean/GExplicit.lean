import GJump

/-!
# The two-stage optimizer and its strict upper certificate

Weight node i by r i. This removes node zero and trades just one
order condition for a second application of T. In the reverse
direction we must rule out all three stages at every better radius.
-/

noncomputable section
namespace Threshold
open Polynomial Finset

lemma GridRule.two_moments {r : ℝ} {p k : ℕ} {w : Fin k → ℝ}
    (hw : GridRule r (p+1) k w) (hr : 0 < r)
    (q : ℝ[X]) (hq : q.natDegree ≤ p) :
    ∑ i : Fin k, (r * i.val * w i) * (T r (T r q)).eval (i.val : ℝ) = q.eval 0 := by
  have hd : (X * T r (T r q)).natDegree ≤ p+1 := by
    apply natDegree_mul_le.trans
    rw [natDegree_X,T_deg,T_deg]
    omega
  have hm := hw.2.2 (U r (X * T r (T r q))) ((U_deg _ _).le.trans hd)
  rw [T_U] at hm
  calc
    _ = r * ∑ i : Fin k, w i * (X * T r (T r q)).eval (i.val : ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [eval_mul,eval_X]
      ring
    _ = r * moment0 r (X * T r (T r q)) := by rw [hm]; rfl
    _ = _ := by rw [moment_X_mul,U_T,U_T,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

theorem GridRule.explicit_lower {r : ℝ} {p k : ℕ} {w : Fin k → ℝ}
    (hw : GridRule r (p+1) k w) (hr : 0 < r) : Feasible 2 k p r := by
  let e (i : Fin k) : Fin k × Fin (2+1) := (⟨i.val-1,by omega⟩,⟨2,by decide⟩)
  let γ (a : Fin k × Fin (2+1)) := ∑ i, if e i = a then r * i.val * w i else 0
  have hp (a) : 0 ≤ γ a := by
    refine sum_nonneg fun i _ => ?_
    split
    · exact mul_nonneg (mul_nonneg hr.le (Nat.cast_nonneg _)) (hw.1 i)
    · exact le_rfl
  have hm (q : ℝ[X]) (hq : q.natDegree ≤ p) :
      ∑ a, γ a * cell r (a.1.val+1) a.2.val q = q.eval 0 := by
    rw [← hw.two_moments hr q hq]
    simp only [γ,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_ite_eq,ite_eq_left (mem_univ _)]
    change (r * i.val * w i) * (T r (T r q)).eval (↑(i.val-1+1) : ℝ) = _
    by_cases h : i.val = 0
    · simp [h]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val)]
  refine ⟨γ,hp,?_,hm⟩
  have hs := hm 1 (by simp)
  have hc (i j : ℕ) : cell r i j 1 = 1 := by
    have he : T r 1 = 1 := by simp [T]
    simp [cell,Function.iterate_fixed he]
  simpa [hc] using hs


private lemma at_larger {r t x : ℝ} {q : ℝ[X]} (hr : 0 < r) (h : r < t)
    (h0 : 0 ≤ q.eval x) (h1 : 0 ≤ (T r q).eval x) :
    0 ≤ (T t q).eval x ∧ (0 < q.eval x → 0 < (T t q).eval x) := by
  have ht := hr.trans h
  have he (u : ℝ) (hu : 0 < u) :
      u * (T u q).eval x = u * q.eval x - (derivative q).eval x := by
    rw [T,eval_sub,eval_mul,eval_C,mul_sub,← mul_assoc,mul_inv_cancel₀ hu.ne',one_mul]
  have id : t * (T t q).eval x = (t-r) * q.eval x + r * (T r q).eval x := by
    rw [he t ht,he r hr]
    ring
  constructor
  · exact nonneg_of_mul_nonneg_right (id.symm ▸
      add_nonneg (mul_nonneg (sub_nonneg.mpr h.le) h0) (mul_nonneg hr.le h1)) ht
  · intro hp
    apply pos_of_mul_pos_right _ ht.le
    rw [id]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hp) (mul_nonneg hr.le h1)

private lemma bigger_stages {r t : ℝ} {i : ℕ} {q : ℝ[X]} (hr : 0 < r) (h : r < t)
    (h0 : 0 < q.eval (i:ℝ)) (h1 : 0 ≤ (T r q).eval (i:ℝ))
    (h2 : 0 ≤ (T r (T r q)).eval (i:ℝ)) (j : Fin 3) :
    0 < cell t i j.val q := by
  have he : T r (T t q) = T t (T r q) := by
    simp only [T, map_sub, derivative_C_mul]
    ring
  have ht := (at_larger hr h h0.le h1).2 h0
  have ht' := (at_larger hr h h1 h2).1
  rw [← he] at ht'
  have htt := (at_larger hr h ht.le ht').2 ht
  rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 by omega) with e | e | e
  · rw [e]; exact h0
  · rw [e]; exact ht
  · rw [e]; exact htt


private lemma shift_ne {H : ℝ[X]} (hn : H ≠ 0) (a : ℝ) :
    H.comp (X + C a) ≠ 0 := by
  intro hz
  have h := congrArg (fun F : ℝ[X] => F.comp (X - C a)) hz
  simp only [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,zero_comp] at h
  exact hn h

/-- At least one pair of nodes gives a strictly positive value,
even after passage to any prescribed positive lag. -/
private lemma positive_stages {r : ℝ} {p k : ℕ} {w : Fin k → ℝ} {H : ℝ[X]}
    (g : SharpGrid r (p+1) k w H) (he : Even (p+1)) {i : ℕ} (hi : 0 < i) :
    0 < (U r (U r H)).eval (i:ℝ) ∧
    0 ≤ (U r H).eval (i:ℝ) ∧ 0 ≤ H.eval (i:ℝ) := by
  have hn : H ≠ 0 := fun h => g.contact.1 (by rw [h,mul_zero])
  have hd := g.degree
  rw [natDegree_X_mul hn] at hd
  have hg (j : ℕ) (hj : 0 < j) : 0 ≤ H.eval (j:ℝ) := by
    have h := g.contact.2.1 j
    rw [eval_mul,eval_X] at h
    exact nonneg_of_mul_nonneg_right h (Nat.cast_pos.mpr hj)
  let F := H.comp (X + C (i:ℝ))
  have hn' : F ≠ 0 := shift_ne hn _
  have hf : F.natDegree ≤ p+1 := (shift_degree _ H).trans (by omega)
  have hg' : Grid F := by
    intro j
    simpa [F,eval_comp] using hg (j+i) (by omega)
  have hp := double_pos g.positive he w g.rule.1 g.rule.2.1 g.rule.2.2 hn' hf hg'
  have h0 := g.admissible _ hf hg'
  simp only [F, moment0,U_translate,eval_comp,eval_add,eval_X,eval_C,zero_add] at hp h0
  exact ⟨hp,h0,hg i hi⟩

theorem SharpGrid.explicit_upper {r t : ℝ} {p k l : ℕ} {w : Fin k → ℝ} {H : ℝ[X]}
    (g : SharpGrid r (p+1) k w H) (he : Even (p+1)) (h : Feasible 2 l p t) :
    t ≤ r := by
  by_contra! hrt
  let q := U r (U r H)
  have hn : H ≠ 0 := fun h => g.contact.1 (by rw [h,mul_zero])
  have hd := g.degree
  rw [natDegree_X_mul hn] at hd
  have hz : q.eval 0 = 0 := by
    have h0 := g.contact.2.2
    rw [moment_X_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (inv_pos.mpr g.positive).ne'
  have ht (a : Fin l × Fin (2+1)) : 0 < cell t (a.1.val+1) a.2.val q := by
    obtain ⟨h0,h1,h2⟩ := positive_stages g he (Nat.succ_pos a.1.val)
    exact bigger_stages g.positive hrt h0 (by rw [T_U]; exact h1)
      (by rw [T_U,T_U]; exact h2) a.2
  obtain ⟨v,hv,hs,hm⟩ := h
  have hp : ∃ a, 0 < v a := by
    by_contra! no
    have hb := sum_eq_zero (s := univ) (f := v) fun a _ => le_antisymm (no a) (hv a)
    linarith
  obtain ⟨a,ha⟩ := hp
  have hq : q.natDegree ≤ p := by rw [show q = U r (U r H) from rfl,U_deg,U_deg]; omega
  have h0 := hm q hq
  rw [hz] at h0
  exact (ne_of_gt (sum_pos' (fun b _ => mul_nonneg (hv b) (ht b).le)
    ⟨a,mem_univ _,mul_pos ha (ht a)⟩)) h0

end Threshold
