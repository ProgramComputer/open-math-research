import Bellman

/-! From finite-horizon values to one optimal policy for all initial states.
The work bound decreases on every branch of a legal action, so extending
the horizon past that bound cannot affect the value. -/
noncomputable section
namespace Turnpike

variable {p : ℝ} {m k n t u : ℕ} {D : Jobs} {π : Policy}

private lemma cost_busy (busy : 0 < n + D.card) :
    cost p k π (t+1) n D = 1 + after p k (cost p k π t) n (π n D) := by
  simp only [cost, ite_eq_right busy.ne']

private def Stops (F : ℕ → Value) : Prop :=
  ∀ (t n : ℕ) (D : Jobs), n + D.card = 0 → F t n D = 0

private lemma cost_stops (p : ℝ) (k : ℕ) (π : Policy) : Stops (cost p k π) := by
  intro t n D h
  cases t with
  | zero => rfl
  | succ t => simp only [cost, ite_eq_left h]

private lemma best_stops (p : ℝ) (m k : ℕ) : Stops (best p m k) := by
  intro t n D h
  cases t with
  | zero => rfl
  | succ t => simp only [best, ite_eq_left h]

/-- Compare two recursions at possibly different sufficient horizons.
One step consumes one unit of horizon on both sides. Strong induction on
work supplies agreement on every valid state of smaller rank. -/
private lemma agree_above_work {F G : ℕ → Value} (hF : Stops F) (hG : Stops G)
    (step : ∀ (t u n : ℕ) (D : Jobs), 0 < n + D.card → valid k D →
      work k n D ≤ t+1 → work k n D ≤ u+1 →
      (∀ b R, valid k R → work k b R < work k n D → F t b R = G u b R) →
      F (t+1) n D = G (u+1) n D)
    (hd : valid k D) (ht : work k n D ≤ t) (hu : work k n D ≤ u) :
    F t n D = G u n D := by
  suffices aux : ∀ (r t u n : ℕ) (D : Jobs), work k n D = r → valid k D →
      r ≤ t → r ≤ u → F t n D = G u n D from
    aux _ t u n D rfl hd ht hu
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro t u n D hr hv ht hu
    subst r
    by_cases h : n + D.card = 0
    · rw [hF t n D h, hG u n D h]
    have busy := Nat.pos_of_ne_zero h
    have hw := work_pos busy k
    cases t with
    | zero => omega
    | succ t =>
      cases u with
      | zero => omega
      | succ u =>
        apply step t u n D busy hv ht hu
        intro b R hR lt
        exact ih _ lt t u b R rfl hR (by omega) (by omega)

lemma cost_stable (hp : Prob p) (hm : 0 < m) (ha : Allowed m k π)
    (hd : valid k D) (ht : work k n D ≤ t) (hu : work k n D ≤ u) :
    cost p k π t n D = cost p k π u n D := by
  refine agree_above_work (cost_stops p k π) (cost_stops p k π) ?_ hd ht hu
  intro r s b R busy hv _ _ ih
  rw [cost_busy busy, cost_busy busy, after_eq hp hm busy hv (ha b R hv) ih]

/- The minimizing actions for the two horizons can differ. Evaluating
the second minimizer at the first horizon gives a one-sided bound. -/
private lemma compare_minima (hp : Prob p) (hm : 0 < m) (busy : 0 < n + D.card)
    (hd : valid k D)
    (h : ∀ b R, valid k R → work k b R < work k n D →
      best p m k t b R = best p m k u b R) :
    best p m k (t+1) n D ≤ best p m k (u+1) n D := by
  have ha := pick_legal p m k (best p m k u) n D
  rw [best_step (t := u) busy, ← after_eq hp hm busy hd ha h]
  exact best_le busy ha

lemma best_stable (hp : Prob p) (hm : 0 < m) (hd : valid k D)
    (ht : work k n D ≤ t) (hu : work k n D ≤ u) :
    best p m k t n D = best p m k u n D := by
  refine agree_above_work (best_stops p m k) (best_stops p m k) ?_ hd ht hu
  intro r s b R busy hv _ _ ih
  exact le_antisymm (compare_minima hp hm busy hv ih)
    (compare_minima hp hm busy hv (fun i S v l => (ih i S v l).symm))

/-- Even at a truncated horizon, every allowed policy costs at least
the Bellman minimum. -/
lemma best_le_cost (hp : Prob p) (hm : 0 < m) (ha : Allowed m k π)
    (hd : valid k D) : best p m k t n D ≤ cost p k π t n D := by
  induction t generalizing n D with
  | zero => exact le_rfl
  | succ t ih =>
    by_cases h : n + D.card = 0
    · exact (best_stops p m k (t+1) n D h).le.trans (cost_stops p k π (t+1) n D h).ge
    have busy := Nat.pos_of_ne_zero h
    rw [cost_busy busy]
    refine (best_le busy (ha n D hd)).trans (add_le_add le_rfl ?_)
    apply after_le hp hm busy hd (ha n D hd)
    intro b R hv _
    exact ih (n := b) (D := R) hv

/-- The cutoff action tests only fresh jobs. Elsewhere use the current
state's work bound as a sufficient horizon for every continuation. -/
def turnpikePolicy (p : ℝ) (m k : ℕ) : Policy := fun n D =>
  if k*(m-1)+1 ≤ n then ⟨m, 0, D⟩
  else pick p m k (best p m k (work k n D)) n D

lemma turnpike_allowed (hk : 0 < k) : Allowed m k (turnpikePolicy p m k) := by
  intro n D _
  by_cases h : k*(m-1)+1 ≤ n
  · have hmul := Nat.mul_le_mul_right (m-1) (show 1 ≤ k by omega)
    rw [one_mul] at hmul
    have enough : m ≤ n := by omega
    simp only [turnpikePolicy, ite_eq_left h]
    refine ⟨enough, zero_add D, ?_⟩
    change m + (0 : Jobs).card = min m (n + D.card)
    rw [Multiset.card_zero, Nat.add_zero, min_eq_left (show m ≤ n + D.card by omega)]
  · simp only [turnpikePolicy, ite_eq_right h]
    exact pick_legal _ _ _ _ _ _

private lemma policy_step (hp : Prob p) (hm : 0 < m)
    (high : ∀ (t n : ℕ) (D : Jobs), valid k D → k*(m-1)+1 ≤ n →
      best p m k (t+1) n D = 1 + batch p k m (fun T => best p m k t (n-m) (D+T)))
    (busy : 0 < n + D.card) (hd : valid k D) (ht : work k n D ≤ t+1) :
    best p m k (t+1) n D = 1 + after p k (best p m k t) n (turnpikePolicy p m k n D) := by
  by_cases h : k*(m-1)+1 ≤ n
  · rw [high t n D hd h]
    simp only [turnpikePolicy, ite_eq_left h, after, serve_zero, zero_add]
  · simp only [turnpikePolicy, ite_eq_right h]
    rw [best_stable hp hm hd ht (Nat.le_succ (work k n D)), best_step busy]
    apply congrArg (fun x : ℝ => 1 + x)
    apply after_eq hp hm busy hd (pick_legal p m k (best p m k (work k n D)) n D)
    intro b R hv lt
    exact best_stable hp hm hv lt.le (by omega)

/-- An optimal all-fresh action at the cutoff for each finite horizon
yields a single policy minimizing expected makespan from every state. -/
theorem conclude
    (cutoff : ∀ (p : ℝ) (m k t n : ℕ) (D : Jobs), 2 < m → 0 < k → Prob p →
      valid k D → k*(m-1)+1 ≤ n →
      best p m k (t+1) n D = 1 + batch p k m (fun T => best p m k t (n-m) (D+T))) :
    Claim := by
  intro m k hm hk p h0 h1
  have hp : Prob p := ⟨h0, h1⟩
  have hm' : 0 < m := by omega
  constructor
  · intro σ hσ n D hd t ht
    exact cost_stable hp hm' hσ hd ht le_rfl
  have ha : Allowed m k (turnpikePolicy p m k) := turnpike_allowed hk
  refine ⟨turnpikePolicy p m k, ha, ?_, ?_⟩
  · intro n D _ h
    simp only [turnpikePolicy, ite_eq_left h]
  intro σ hσ n D hd
  have attained : makespan p k (turnpikePolicy p m k) n D =
      best p m k (work k n D) n D := by
    refine agree_above_work (cost_stops p k (turnpikePolicy p m k))
      (best_stops p m k) ?_ hd le_rfl le_rfl
    intro r s b R busy hv _ hs ih
    rw [cost_busy busy, policy_step hp hm' (fun i j S => cutoff p m k i j S hm hk hp)
      busy hv hs, after_eq hp hm' busy hv (ha b R hv) ih]
  exact attained.le.trans (best_le_cost hp hm' hσ hd)

end Turnpike
