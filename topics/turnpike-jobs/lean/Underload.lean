import Bellman

/-! When all jobs fit, service is compulsory. A one-unit head start
cannot hurt in the deterministic state after this common round. -/
noncomputable section
namespace Turnpike

variable {p : ℝ} {m k t n : ℕ} {D : Jobs}

lemma all_run (busy : 0 < n+D.card) (free : n+D.card ≤ m) :
    best p m k (t+1) n D = 1 + batch p k n (fun T => best p m k t 0 (serve D + T)) := by
  obtain ⟨r,A,B,le,part,paid,eq⟩ := best_action p m k t n D busy
  rw [min_eq_right free,← part,Multiset.card_add] at paid
  have er : r = n := by omega
  have eb := Multiset.card_eq_zero.mp (show B.card = 0 by omega)
  subst r B
  rw [add_zero] at part
  simpa only [Nat.sub_self,add_zero,part] using eq

lemma deterministic (busy : 0 < D.card) (free : D.card ≤ m) :
    best p m k (t+1) 0 D = 1 + best p m k t 0 (serve D) := by
  have eq := all_run (p := p) (n := 0) (t := t) (k := k) (m := m) (D := D)
    (by omega) (by omega)
  simpa only [batch,add_zero] using eq

lemma earlier (p : ℝ) (k t j : ℕ) (free : D.card + 1 ≤ m) :
    best p m k t 0 (D + mark j) ≤ best p m k t 0 (D + {j}) := by
  induction t generalizing D j with
  | zero => exact le_rfl
  | succ t ih =>
    rw [deterministic (D := D + {j}) (by simp) (by simpa using free), serve_add,serve_one]
    cases j with
    | zero =>
      simp only [mark,add_zero]
      by_cases h : D = 0
      · subst D
        simp [best_zero]
      · have e := mt Multiset.card_eq_zero.mp h
        rw [deterministic (by omega) (by omega)]
    | succ j =>
      rw [mark,deterministic (by simp) (by simpa using free),serve_add,serve_one]
      exact add_le_add_right (ih j (Nat.succ_le_succ (card_serve D) |>.trans free)) _

/-- If an additional machine is free, even the long result of the early
test can be served in the same slot as the marked unit. -/
lemma idle (hp : Prob p) (k t n : ℕ) (D : Jobs) (room : n+1+D.card < m) :
    p * best p m k (t+1) n (D + {0}) +
     (1-p) * best p m k (t+1) n (D + {0} + mark k) ≤ best p m k (t+1) (n+1) D := by
  have e : serve (D + {0}) = serve D := by rw [serve_add,serve_one,mark,add_zero]
  have sz := mark_card k
  have goal : batch p k n (fun T => best p m k t 0 (serve (D+{0}+mark k)+T)) ≤
      batch p k n (fun T => best p m k t 0 (serve D+(T+mark k))) := by
    apply batch_le hp
    intro T hT
    rw [serve_add,e,add_right_comm,← add_assoc]
    cases k with
    | zero => simp [mark]
    | succ j =>
      rw [mark,serve_one]
      apply earlier
      rw [Multiset.card_add]
      have := card_serve D
      have := hT.2.2
      omega
  have a : (D+({0} : Jobs)).card = D.card+1 := by simp
  have b : (D+({0} : Jobs)+mark k).card = D.card+1+(mark k).card := by
    rw [Multiset.card_add,a]
  rw [all_run (n := n) (D := D+{0}) (by omega) (by omega),
      all_run (n := n) (D := D+{0}+mark k) (by omega) (by omega),
      all_run (n := n+1) (D := D) (by omega) (by omega),batch]
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left goal (sub_nonneg.mpr hp.2)]

end Turnpike
