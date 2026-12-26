import RQuestion
import Mathlib.Tactic.Linarith

/-!
# Sharp examples with positive demand

Each device has unit charging efficiency and can charge or discharge its
entire capacity in one slot. Both lower bounds hold on [1, n+1]^n. They
apply to arbitrary causal controllers and do not use an optimal policy.
-/

noncomputable section
namespace Recharge.SharpExamples

variable {n : ℕ} {B c : ℝ}

/-- The two examples differ only in their storage capacities. -/
def ex_device (hn : 0 < n) (hB : 0 ≤ B) : Box where
  n := n
  B := B
  lo := fun _ => 1
  hi := fun _ => (n : ℝ) + 1
  r := fun _ => 1
  charge := fun _ => B
  release := fun _ => B
  horizon := hn
  capacity := hB
  bounds := fun _ _ => le_add_of_nonneg_left (Nat.cast_nonneg n)
  eff := fun _ _ => ⟨zero_lt_one, le_rfl⟩
  rates := fun _ _ => ⟨hB, hB⟩

private lemma ex_slot_le (d : Path) {j k : ℕ} (hj : j < k) :
    d j ≤ peak d k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [peak]
    by_cases h : j = k
    · subst j
      exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

private lemma ex_peak_le (q : Path) (k : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hq : ∀ j, j < k → q j ≤ u) : peak q k ≤ u := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    rw [peak]
    exact max_le (ih fun j hj => hq j (by omega)) (hq k (by omega))

private lemma ex_opt_le {p : Box} {d q : Path} {u : ℝ}
    (hf : Feasible p d q) (h : peak q p.n ≤ u) : optimum p d ≤ u := by
  refine csInf_le ⟨0, ?_⟩ ⟨q, hf, h⟩
  rintro _ ⟨v, _, hv⟩
  refine le_trans ?_ hv
  suffices h0 : ∀ k, 0 ≤ peak v k from h0 p.n
  intro k
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (le_max_left _ _)

private lemma ex_draw (p : Box) (i : ℕ) (x : ℝ) : x ≤ debit p i x :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- The clairvoyant controller can reserve its entire battery for slot t. -/
private lemma ex_single (hn : 0 < n) (hB : 0 ≤ B) (d q : Path) (t : ℕ)
    (hq : ∀ j, j < n → 0 ≤ q j)
    (hd : ∀ j, j < n → d j - q j = if j = t then B else 0) :
    Feasible (ex_device hn hB) d q := by
  refine ⟨fun j => if j ≤ t then B else 0, ite_eq_left (Nat.zero_le _), ?_, ?_⟩
  · intro j _
    change 0 ≤ (if j ≤ t then B else 0) ∧ (if j ≤ t then B else 0) ≤ B
    split <;> simp [hB]
  · intro j hj
    refine ⟨hq j hj, ?_, ?_⟩
    · rw [hd j hj]
      change (if j = t then B else 0) ≤ B
      split <;> simp [hB]
    · rw [hd j hj]
      have hz : -B ≤ 0 := neg_nonpos.mpr hB
      rcases lt_trichotomy j t with hl | he | hg
      · simp [debit, ex_device, hl.ne, hl.le, Nat.succ_le_of_lt hl, max_eq_left hz]
      · subst j
        simp [debit, ex_device, max_eq_left (hz.trans hB)]
      · simp [debit, ex_device, hg.ne', not_le.mpr hg, not_le.mpr (Nat.lt_succ_of_lt hg),
          max_eq_left hz]

/-- On the all-ones profile the battery of capacity n covers every purchase. -/
private lemma ex_flat (hn : 0 < n) :
    optimum (ex_device hn (Nat.cast_nonneg n)) (fun _ => 1) ≤ 0 := by
  apply ex_opt_le (q := fun _ => 0) _ (ex_peak_le _ _ le_rfl fun _ _ => le_rfl)
  refine ⟨fun j => (n : ℝ) - j, by simp [ex_device], ?_, ?_⟩
  · intro j hj
    exact ⟨sub_nonneg.mpr (Nat.cast_le.mpr hj), sub_le_self _ (Nat.cast_nonneg j)⟩
  · intro j _
    have hn' : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hneg : -(n : ℝ) ≤ 1 := by linarith
    refine ⟨le_rfl, by simpa [ex_device] using hn', ?_⟩
    simp [debit, ex_device, max_eq_left hneg]

/-- Prefixes of ones force zero purchases. An unexpected final demand
of n+1 then costs at least n, whereas a clairvoyant controller pays one. -/
theorem ex_cost_lower (hn : 0 < n)
    (h : Possible (ex_device hn (Nat.cast_nonneg n)) .cost c) :
    (n : ℝ) ≤ c := by
  let p := ex_device hn (Nat.cast_nonneg n)
  let t := n - 1
  have ht : t < n := by unfold t; omega
  have hn' : (n : ℝ) = (t : ℝ) + 1 := by
    rw [← Nat.cast_succ, show t.succ = n by unfold t; omega]
  let d : Path := fun j => if j = t then (n : ℝ) + 1 else 1
  let e : Path := fun _ => 1
  have he : Allowed p e := fun j hj => ⟨le_rfl, p.bounds j hj⟩
  have hd : Allowed p d := by
    intro j hj
    unfold d
    split
    · exact ⟨p.bounds j hj, le_rfl⟩
    · exact he j hj
  have hoff : optimum p d ≤ 1 := by
    apply ex_opt_le (q := fun _ => 1) _ (ex_peak_le _ _ zero_le_one fun _ _ => le_rfl)
    refine ex_single hn _ _ _ t (fun _ _ => zero_le_one) ?_
    intro j _
    by_cases hj : j = t <;> simp [d, hj]
  obtain ⟨A, hc, hA, hw⟩ := h
  have hc' : 0 ≤ c := zero_le_one.trans hc
  have hflat : peak (A e) n ≤ c * optimum p e := (hw e he).2
  have hzero : peak (A e) n ≤ 0 := by
    exact hflat.trans (mul_nonpos_of_nonneg_of_nonpos hc' (ex_flat hn))
  have hlast : peak (A d) n ≤ c * optimum p d := (hw d hd).2
  have hpay : A d t ≤ c :=
    (ex_slot_le _ ht).trans (hlast.trans (mul_le_of_le_one_right hc' hoff))
  obtain ⟨b, hb, hbnd, hstep⟩ := (hw d hd).1
  have hpref : ∀ i, i ≤ t → b i ≤ (n : ℝ) - i := by
    intro i hi
    induction i with
    | zero => simp [hb, ex_device]
    | succ i ih =>
      have hit : i < t := hi
      have hi' : i < n := hit.trans ht
      have heq : ∀ j, j ≤ i → d j = e j := by
        intro j hj
        simp [d, e, (hj.trans_lt hit).ne]
      have hq : A d i ≤ 0 := by
        rw [hA d e hd he i hi' heq]
        exact (ex_slot_le _ hi').trans hzero
      have hdec := (hstep i hi').2.2
      have hl := ex_draw p i (d i - A d i)
      rw [heq i le_rfl] at hl
      change 1 - A d i ≤ debit p i (1 - A d i) at hl
      rw [heq i le_rfl] at hdec
      change b (i + 1) ≤ b i - debit p i (1 - A d i) at hdec
      rw [Nat.cast_succ]
      linarith [ih hit.le]
  have hdec := (hstep t ht).2.2
  have hd' : d t = (n : ℝ) + 1 := by simp [d]
  have hdebit := ex_draw p t (d t - A d t)
  have hnn := (hbnd (t+1) ht).1
  linarith [hpref t le_rfl]

/-- Every prefix of the rising profile can be completed by ones.
The offline controller can save one on this completion. The online
controller must save at least 1/c now, for each of the n slots. -/
theorem ex_saving_lower (hn : 0 < n)
    (h : Possible (ex_device hn zero_le_one) .saving c) :
    (n : ℝ) ≤ c := by
  let p := ex_device hn zero_le_one
  let d : Path := fun j => (j : ℝ) + 2
  have hd : Allowed p d := by
    intro j hj
    change 1 ≤ (j : ℝ) + 2 ∧ (j : ℝ) + 2 ≤ (n : ℝ) + 1
    have hle : ((j + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr hj
    rw [Nat.cast_succ] at hle
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨A, hc, hA, hw⟩ := h
  have hc' : 0 ≤ c := zero_le_one.trans hc
  have hdraw : ∀ i, i < n → 1 ≤ c * (d i - A d i) := by
    intro i hi
    let e : Path := fun j => if j ≤ i then d j else 1
    have heq : ∀ j, j ≤ i → d j = e j := by
      intro j hj
      simp [e, hj]
    have he : Allowed p e := by
      intro j hj
      unfold e
      split
      · exact hd j hj
      · exact ⟨le_rfl, p.bounds j hj⟩
    have hothers : ∀ j, j ≠ i → e j ≤ (i : ℝ) + 1 := by
      intro j hji
      unfold e
      split
      next hj =>
        have hlt : j + 1 ≤ i := lt_of_le_of_ne hj hji
        have hle : ((j + 1 : ℕ) : ℝ) ≤ i := Nat.cast_le.mpr hlt
        rw [Nat.cast_succ] at hle
        unfold d
        linarith
      next => exact le_add_of_nonneg_left (Nat.cast_nonneg i)
    have hpeak : peak e n = d i := by
      apply le_antisymm
      · apply ex_peak_le _ _ (zero_le_one.trans (hd i hi).1)
        intro j _
        by_cases hj : j = i
        · subst j
          exact (heq i le_rfl).symm.le
        · exact (hothers j hj).trans (by unfold d; linarith)
      · rw [heq i le_rfl]
        exact ex_slot_le _ hi
    have hoff : optimum p e ≤ (i : ℝ) + 1 := by
      let q : Path := fun j => if j = i then (i : ℝ) + 1 else e j
      have hpos : 0 ≤ (i : ℝ) + 1 := add_nonneg (Nat.cast_nonneg i) zero_le_one
      apply ex_opt_le (q := q)
      · apply ex_single hn _ _ _ i
        · intro j hj
          unfold q
          split
          · exact hpos
          · exact zero_le_one.trans (he j hj).1
        · intro j _
          by_cases hj : j = i
          · subst j
            simp [q, e, d]
            linarith
          · simp [q, hj]
      · apply ex_peak_le _ _ hpos
        intro j _
        unfold q
        split
        · exact le_rfl
        next hj => exact hothers j hj
    have hs : peak e n - optimum p e ≤ c * (peak e n - peak (A e) n) := (hw e he).2
    rw [hpeak] at hs
    rw [hA d e hd he i hi heq]
    calc
      1 ≤ d i - optimum p e := by unfold d; linarith
      _ ≤ c * (d i - peak (A e) n) := hs
      _ ≤ c * (d i - A e i) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left (ex_slot_le _ hi) _) hc'
  obtain ⟨b, hb, hbnd, hstep⟩ := (hw d hd).1
  have hpref : ∀ i, i ≤ n → c * b i + i ≤ c := by
    intro i hi
    induction i with
    | zero => simp [hb, ex_device]
    | succ i ih =>
      have hdec : b (i+1) ≤ b i - (d i - A d i) :=
        (hstep i hi).2.2.trans (sub_le_sub_left (ex_draw p _ _) _)
      rw [Nat.cast_succ]
      linarith [ih (Nat.le_of_succ_le hi), mul_le_mul_of_nonneg_left hdec hc', hdraw i hi]
  linarith [hpref n le_rfl, mul_nonneg hc' (hbnd n le_rfl).1]

private lemma ex_least (ho : OnlineOptimum) (p : Box) (g : Goal)
    (hl : ∀ c, Possible p g c → (p.n : ℝ) ≤ c) :
    IsLeast {c | Possible p g c} (p.n : ℝ) := by
  obtain ⟨v, _, _, hv, _, hmin, _⟩ := (ho p g).2
  exact (le_antisymm hv (hl v hmin.1)) ▸ hmin

/-- The uniform upper bound from online optimality is sharp for each
objective and every positive horizon. -/
theorem sharp_of_online (ho : OnlineOptimum) : Sharp := by
  intro n hn g
  cases g with
  | cost =>
    refine ⟨ex_device hn (Nat.cast_nonneg n), rfl, fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
    exact ex_least ho _ _ fun _ h => ex_cost_lower hn h
  | saving =>
    refine ⟨ex_device hn zero_le_one, rfl, fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
    exact ex_least ho _ _ fun _ h => ex_saving_lower hn h

end Recharge.SharpExamples
