import Laws

noncomputable section
namespace Mixing
open Finset

variable {D : System} {a b s t : ℝ}

lemma law_scale (D : System) (hd : ∀ c, (D c).good)
    (w : Policy) (n : ℕ) :
    law D w (fixed (D true)) n = fixed (D true) + (fixed (D false)-fixed (D true))*
      run (slope (D true)) (slope (D false)) 0 w n := by
  induction n with
  | zero => simp [law, run]
  | succ n ih =>
    rw [law, run, ih]
    generalize run (slope (D true)) (slope (D false)) 0 w n = x
    cases w n
    · simp only [step, Bool.false_eq_true, ite_false]
      linarith [fixed_point _ (hd false), act_diff (D false)
        (fixed (D true)+(fixed (D false)-fixed (D true))*x) (fixed (D false))]
    · simp only [step, ite_true]
      linarith [fixed_point _ (hd true), act_diff (D true)
        (fixed (D true)+(fixed (D false)-fixed (D true))*x) (fixed (D true))]

/-- Remove a linear potential so that the second reward is constant.
Multiplying by the fixed-point separation works even if it vanishes. -/
lemma normalize (hd : ∀ c, (D c).good) :
    ∃ A B l : ℝ, ∀ P : Policy → Prop,
    Wins (money (slope (D true)) (slope (D false)) A B l 0) P → Wins (scores D 0) P := by
  let a := slope (D true)
  let b := slope (D false)
  let s := fixed (D true)
  let t := fixed (D false)
  let C := -(diffPay (D false)*(t-s))/(1-b)
  let l := diffPay (D true)*(t-s)+C*(1-a)
  let A := (D true).pay s
  let B := (D false).pay t
  have ha : |a| < 1 := (hd true).2.2.2.2
  have hb : |b| < 1 := (hd false).2.2.2.2
  have he : C*(1-b) = -(diffPay (D false)*(t-s)) :=
    div_mul_cancel₀ _ (sub_pos.mpr (abs_lt.mp hb).2).ne'
  have single (x : ℝ) (d : Bool) :
      (D d).pay (s+(t-s)*x) = fee A B l d x + C*(step a b d x - x) := by
    cases d
    · simp only [fee, step, Bool.false_eq_true, ite_false]
      unfold B
      linarith [pay_diff (D false) (s+(t-s)*x) t, congrArg (fun u => u*x) he]
    · simp only [fee, step, ite_true]
      unfold A l
      linarith [pay_diff (D true) (s+(t-s)*x) s]
  have htot (w : Policy) (n : ℕ) :
      total D w s n = money a b A B l 0 w n + C*run a b 0 w n := by
    induction n with
    | zero => simp [total, money, run]
    | succ n ih =>
      rw [total_next, money, run, ih, law_scale D hd]
      change _ + (D (w n)).pay (s+(t-s)*run a b 0 w n) = _
      rw [single]
      ring
  refine ⟨A, B, l, fun P hw => ?_⟩
  have hw' : Wins (scores D s) P := by
    apply hw.of_close (B := |C| * (|1-b|/(1-max |a| |b|)))
    intro w n
    change |money a b A B l 0 w n-total D w s n| ≤ _
    rw [htot, abs_sub_comm, add_sub_cancel_left, abs_mul]
    exact mul_le_mul_of_nonneg_left (run_bound ha hb w n) (abs_nonneg C)
  exact hw'.of_close (fun w n => cost_distance hd w n s 0)

end Mixing
end
