import RPolicy

/-! A uniform bound also excludes singular ratios with positive numerator
and vanishing denominator. The two objectives use different arguments. -/
noncomputable section
namespace Recharge

variable {p : Box} {d q : Path} {s t : ℕ} {v : ℝ}

lemma horizon_ge (p : Box) : (1 : ℝ) ≤ p.n := by exact_mod_cast p.horizon

lemma draw_budget (p : Box) (x : Path) (hv : 0 ≤ v)
    (h : ∀ i, i < p.n → x i ≤ v) (s : ℕ) (ht : t ≤ p.n) :
    draw p x s t ≤ (t : ℝ) * v := by
  induction t with
  | zero => simp [draw]
  | succ t ih =>
    rw [draw, Nat.cast_succ,add_mul,one_mul]
    split
    · exact add_le_add (ih (Nat.le_of_succ_le ht))
        ((debit_mono ht (h t ht)).trans_eq (debit_pos_side ht hv))
    · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hv) hv

lemma saving_budget (p : Box) (d : Path) (i : ℕ) (hi : i < p.n) :
    d i - policy p .saving p.n d i ≤ p.B / (p.n : ℝ) := by
  have h := (slot_limits (opt_feasible p (finish p d i)) hi).2.2
  have k := peak_at (finish p d i) hi
  have eq : finish p d i i = d i := by simp [finish]
  rw [eq] at h k
  have cp : 0 < (p.n : ℝ) := zero_lt_one.trans_le (horizon_ge p)
  simp only [policy,cap]
  field_simp
  linarith only [h,mul_nonneg (sub_nonneg.mpr (horizon_ge p)) (sub_nonneg.mpr k)]

lemma draw_compare (p : Box) (hd : ∀ i, i < t → d i = q i)
    {w : Path} (hw : ∀ i, i < t → 0 ≤ w i) (hv : 0 ≤ v)
    (s : ℕ) (ht : t ≤ p.n) :
    draw p (fun i => d i - w i) s t ≤
      draw p (fun i => q i - v) s t + (t : ℝ)*v := by
  induction t with
  | zero => simp [draw]
  | succ t ih =>
    rw [draw,draw,Nat.cast_succ,add_mul,one_mul]
    split
    · have a := ih (fun i hi => hd i (by omega)) (fun i hi => hw i (by omega))
        (Nat.le_of_succ_le ht)
      rw [hd _ t.lt_succ_self]
      linarith only [a,debit_lip (p:=p) ht (hw _ t.lt_succ_self) hv (q t)]
    · exact le_add_of_nonneg_right (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hv) hv)


lemma cost_budget (p : Box) (d : Path) (s : ℕ) (ht : t ≤ p.n) :
    draw p (fun i => d i - policy p .cost p.n d i) s t ≤ p.B := by
  induction t with
  | zero => exact p.capacity
  | succ t ih =>
    rw [draw]
    split
    · rename_i st
      rcases le_total (d t) (policy p .cost p.n d t) with neg|pos
      · have k := debit_mono (p:=p) ht (sub_nonpos.mpr neg)
        rw [debit_pos_side ht le_rfl] at k
        exact (add_le_of_nonpos_right k).trans (ih (Nat.le_of_succ_le ht))
      · let e := finish p d t
        let V := optimum p e
        have nn : 0 ≤ V := opt_nn _ _
        have hm : ∀ i, i ≤ t → d i = e i := by
          intro i hi
          simp [e,finish,hi]
        have a := draw_compare p (t:=t) (d:=d) (q:=e) (fun i hi => hm i hi.le)
          (fun i _ => cap_nn .cost (horizon_ge p) p d i) nn s (Nat.le_of_succ_le ht)
        have b := draw_bound (opt_feasible p e) (st.trans t.le_succ) (show t+1 ≤ p.n from ht)
        have v : 0 ≤ e t - V :=
          sub_nonneg.mpr ((lowV_le .cost (horizon_ge p) p d t).trans (pos.trans_eq (hm _ le_rfl)))
        rw [draw_succ _ _ st, debit_pos_side ht v] at b
        rw [debit_pos_side ht (sub_nonneg.mpr pos)]
        change _ + (d t - p.n * V) ≤ p.B
        have k : (t : ℝ) + 1 ≤ p.n := by exact_mod_cast ht
        linarith only [b,a,hm t le_rfl,mul_le_mul_of_nonneg_right k nn]
    · exact p.capacity

lemma horizon_feasible (p : Box) (g : Goal) (d : Path) : Feasible p d (policy p g p.n d) := by
  refine from_intervals (fun i _ => cap_nn g (horizon_ge p) p d i)
    (fun i hi => (cap_rates g (horizon_ge p) p d i hi).1) ?_
  intro s t _ ht
  cases g with
  | cost => exact cost_budget p d s ht
  | saving =>
    have cp := zero_lt_one.trans_le (horizon_ge p)
    have k := div_nonneg p.capacity cp.le
    apply le_trans (draw_budget p _ k (saving_budget p d) s ht)
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) k)
    exact (mul_div_cancel₀ p.B cp.ne').le

lemma horizon_wins (p : Box) (g : Goal) :
    Wins p g p.n (policy p g p.n) :=
  ⟨horizon_ge p, policy_causal _ _ _, fun d hd =>
    cap_performance (horizon_ge p) hd (horizon_feasible p g d)⟩

end Recharge
