import Periods

noncomputable section
namespace Mixing
open Finset

variable {a b A B l M g : ℝ}

lemma negative_range (ha : |a| < 1) (ha' : a ≤ 0) (hb : |b| < 1) (hb' : b ≤ 0)
    (hM : 1 ≤ M) (e : 1-b+b*(a*M) = M) (w : Policy) (n : ℕ) :
    a*M ≤ run a b 0 w n ∧ run a b 0 w n ≤ M := by
  have h0 : 0 ≤ M := by linarith
  have h1 : a*M ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha' h0
  have h2 : -M ≤ a*M := by
    linarith [mul_le_mul_of_nonneg_right (abs_lt.mp ha).1.le h0]
  induction n with
  | zero => exact ⟨h1, h0⟩
  | succ n ih =>
    rw [run]
    cases w n
    · simp only [step, Bool.false_eq_true, ite_false]
      have h3 := (abs_lt.mp hb).1
      have h4 : 0 ≤ (1-b^2)*(1-a*M) := by
        exact mul_nonneg (by nlinarith [mul_nonneg (show 0 ≤ 1-b by linarith) (show 0 ≤ 1+b by linarith)]) (by linarith)
      constructor
      · linarith [mul_le_mul_of_nonpos_left ih.2 hb',
          congrArg (fun t => b*t) e]
      · linarith [mul_le_mul_of_nonpos_left ih.1 hb']
    · simp only [step, ite_true]
      exact ⟨mul_le_mul_of_nonpos_left ih.2 ha', by
        linarith [mul_le_mul_of_nonpos_left (h2.trans ih.1) ha']⟩

/-- A linear potential pays for the rarer of the two rules. -/
lemma negative_bound (ha : |a| < 1) (ha' : a ≤ 0) (hb : |b| < 1) (hb' : b ≤ 0)
    (hM : 1 ≤ M) (e : 1-b+b*(a*M) = M) (hl : 0 ≤ l)
    (hA : A ≤ g) (hB : B ≤ g) (hg : A+l*M+B ≤ 2*g) :
    ∃ H, ∀ w n, money a b A B l 0 w n ≤ n*g+H := by
  have pm : 0 < M := by linarith
  have pa : 0 < 1-a := by linarith
  let z := min (l*M) (g-B)
  let c := z/((1-a)*M)
  have hc : 0 ≤ c := div_nonneg (le_min (mul_nonneg hl pm.le) (sub_nonneg.mpr hB))
    (mul_pos pa pm).le
  have eq : c*((1-a)*M) = z := div_mul_cancel₀ _ (mul_pos pa pm).ne'
  have hl' : c*(1-a) ≤ l := by
    apply le_of_mul_le_mul_right _ pm
    rw [mul_assoc, eq]
    exact min_le_left _ _
  have hz : A+l*M-z ≤ g := by
    unfold z
    rcases le_total (l*M) (g-B) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have one (d : Bool) (x : ℝ) (h : a*M ≤ x ∧ x ≤ M) :
      fee A B l d x + c*(step a b d x - x) ≤ g := by
    cases d
    · simp only [fee, step, Bool.false_eq_true, ite_false]
      have h' : 1-b+b*x-x ≤ (1-a)*M := by
        linarith [mul_le_mul_of_nonpos_left h.1 hb', h.1]
      have hz' : z ≤ g-B := min_le_right _ _
      linarith [mul_le_mul_of_nonneg_left h' hc]
    · simp only [fee, step, ite_true]
      linarith [mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr hl')]
  refine ⟨-c*(a*M), fun w n => ?_⟩
  have hr := negative_range ha ha' hb hb' hM e w
  have bound : money a b A B l 0 w n + c*run a b 0 w n ≤ n*g := by
    induction n with
    | zero => simp [money, run]
    | succ n ih =>
      rw [money, run, Nat.cast_succ]
      linarith [one (w n) (run a b 0 w n) (hr n)]
  linarith [mul_le_mul_of_nonneg_left (hr n).1 hc]

lemma negative_wins (ha : |a| < 1) (ha' : a ≤ 0) (hb : |b| < 1) (hb' : b ≤ 0)
    (hl : 0 ≤ l) : Wins (money a b A B l 0) SimpleWord := by
  let M := (1-b)/(1-a*b)
  have hp : 0 < 1-a*b := by
    have h := (mul_le_of_le_one_right (abs_nonneg a) hb.le).trans_lt ha
    rw [← abs_mul] at h
    linarith [le_abs_self (a*b)]
  have hM : 1 ≤ M := by
    unfold M
    rw [le_div_iff₀ hp]
    linarith [mul_nonneg_of_nonpos_of_nonpos ha' hb']
  have e : 1-b+b*(a*M) = M := by
    linarith [show M*(1-a*b) = 1-b from div_mul_cancel₀ _ hp.ne']
  rcases le_total (A+l*M+B) (2*max A B) with h | h
  · obtain ⟨H, hu⟩ := negative_bound ha ha' hb hb' hM e hl
      (le_max_left A B) (le_max_right A B) h
    exact pure_max hu
  · let g := (A+l*M+B)/2
    have hg : A+l*M+B = 2*g := by unfold g; ring
    obtain ⟨H, hu⟩ := negative_bound ha ha' hb hb' hM e hl
      (show A ≤ g by linarith [le_max_left A B]) (show B ≤ g by linarith [le_max_right A B]) hg.le
    apply periodic_wins (L:=1) (x:=M) ha hb _ _ hu
    · rw [pow_one]; linarith
    · push_cast; linarith

end Mixing
end
