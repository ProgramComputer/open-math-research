import RQuestion
import Mathlib.Tactic.Linarith

/-!
# Positive offline benchmarks

For a flat demand of one, a battery which falls short by ε units forces
an offline peak of ε/n. A hidden spike in the last slot still forces a
factor arbitrarily close to n. This argument uses no optimality theorem.
-/

noncomputable section
namespace Recharge.SharpPositive

variable {n : ℕ} {ε c : ℝ}

/-- A lossless device on [1, n+1]^n, with capacity and both rates n−ε. -/
def ex_perturb (hn : 0 < n) (_he : 0 < ε) (he' : ε < 1) : Box where
  n := n
  B := n - ε
  lo := fun _ => 1
  hi := fun _ => (n : ℝ) + 1
  r := fun _ => 1
  charge := fun _ => n - ε
  release := fun _ => n - ε
  horizon := hn
  capacity := sub_nonneg.mpr (he'.le.trans (Nat.one_le_cast.mpr hn))
  bounds := fun _ _ => le_add_of_nonneg_left (Nat.cast_nonneg n)
  eff := fun _ _ => ⟨zero_lt_one, le_rfl⟩
  rates := fun _ _ => by
    have hb := sub_nonneg.mpr (he'.le.trans (Nat.one_le_cast.mpr hn))
    exact ⟨hb, hb⟩

private lemma ex_peak_iff (d : Path) (m : ℕ) (u : ℝ) :
    peak d m ≤ u ↔ 0 ≤ u ∧ ∀ j, j < m → d j ≤ u := by
  induction m with
  | zero => simp [peak]
  | succ m ih =>
    rw [peak, max_le_iff, ih]
    constructor
    · rintro ⟨⟨hu, hd⟩, hm⟩
      refine ⟨hu, fun j hj => ?_⟩
      by_cases h : j = m
      · exact h ▸ hm
      · exact hd j (by omega)
    · rintro ⟨hu, hd⟩
      exact ⟨⟨hu, fun j hj => hd j (by omega)⟩, hd m (by omega)⟩

/-- Regardless of recharge, the sum of demand minus purchases cannot
exceed the initial inventory. -/
private lemma ex_balance {p : Box} {d q : Path} (hf : Feasible p d q) :
    ∑ j ∈ Finset.range p.n, (d j - q j) ≤ p.B := by
  obtain ⟨b, hb, hbnd, hs⟩ := hf
  have h : ∀ k, k ≤ p.n → ∑ j ∈ Finset.range k, (d j - q j) ≤ p.B - b k := by
    intro k hk
    induction k with
    | zero => simp [hb]
    | succ k ih =>
      have hx : d k - q k ≤ debit p k (d k - q k) :=
        (le_max_left _ _).trans (le_max_left _ _)
      rw [Finset.sum_range_succ]
      linarith [ih (Nat.le_of_succ_le hk), (hs k hk).2.2]
  exact (h p.n le_rfl).trans (sub_le_self _ (hbnd p.n le_rfl).1)

theorem ex_floor (hn : 0 < n) (he : 0 < ε) (he' : ε < 1)
    (d : Path) (hd : Allowed (ex_perturb hn he he') d) :
    ε / n ≤ optimum (ex_perturb hn he he') d := by
  let p := ex_perturb hn he he'
  have hB : 0 ≤ (n : ℝ) - ε := p.capacity
  have hself : Feasible p d d := by
    refine ⟨fun _ => p.B, rfl, fun _ _ => ⟨hB, le_rfl⟩, fun j hj => ?_⟩
    refine ⟨zero_le_one.trans (hd j hj).1, by simpa [p, ex_perturb] using hB, ?_⟩
    simpa [p, debit, ex_perturb] using hB
  refine le_csInf ⟨peak d n, d, hself, le_rfl⟩ ?_
  rintro v ⟨q, hf, hq⟩
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn : 0 < (n : ℝ))).mpr
  have hb : (∑ j ∈ Finset.range n, (1 - v)) ≤ (n : ℝ) - ε := by
    refine le_trans ?_ (ex_balance hf)
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    exact sub_le_sub (hd j hj').1 (((ex_peak_iff q n v).mp hq).2 j hj')
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hb
  linarith

private lemma ex_upper {p : Box} {d q : Path} {u : ℝ}
    (hu : 0 ≤ u) (hf : Feasible p d q) (hq : ∀ j, j < p.n → q j ≤ u) :
    optimum p d ≤ u := by
  refine csInf_le ⟨0, ?_⟩ ⟨q, hf, (ex_peak_iff _ _ _).mpr ⟨hu, hq⟩⟩
  rintro v ⟨w, _, hw⟩
  exact ((ex_peak_iff w p.n v).mp hw).1

/-- Equal purchases in each slot attain the positive floor on a flat input. -/
theorem ex_flat (hn : 0 < n) (he : 0 < ε) (he' : ε < 1) :
    optimum (ex_perturb hn he he') (fun _ => 1) = ε / n := by
  let p := ex_perturb hn he he'
  let x := ε / (n : ℝ)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx : 0 < x := div_pos he hn'
  have hl : x ≤ 1 := (div_le_iff₀ hn').mpr (by simpa using he'.le.trans (Nat.one_le_cast.mpr hn))
  have hB : p.B = (n : ℝ) * (1-x) := by
    change (n : ℝ) - ε = (n : ℝ) * (1 - ε / n)
    rw [mul_sub, mul_one, mul_div_cancel₀ ε hn'.ne']
  have hunit : 1 - x ≤ p.B := by
    rw [hB]
    exact le_mul_of_one_le_left (sub_nonneg.mpr hl) (Nat.one_le_cast.mpr hn)
  refine le_antisymm ?_ (ex_floor _ _ _ _ fun j hj => ⟨le_rfl, p.bounds j hj⟩)
  apply ex_upper (q := fun _ => x) hx.le _ (fun _ _ => le_rfl)
  refine ⟨fun j => p.B - j * (1-x), by simp [p], ?_, ?_⟩
  · intro j hj
    change 0 ≤ p.B - (j : ℝ) * (1-x) ∧ p.B - (j : ℝ) * (1-x) ≤ p.B
    rw [hB]
    exact ⟨sub_nonneg.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (sub_nonneg.mpr hl)),
      sub_le_self _ (mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr hl))⟩
  · intro j _
    refine ⟨hx.le, hunit, ?_⟩
    have hneg : -p.B ≤ 1-x := (neg_nonpos.mpr p.capacity).trans (sub_nonneg.mpr hl)
    change p.B - ((j + 1 : ℕ) : ℝ) * (1-x) ≤ p.B - j * (1-x) - max (max (1-x) (1*(1-x))) (-p.B)
    rw [one_mul, max_self, max_eq_left hneg, Nat.cast_succ]
    linarith

/-- A final demand n+1−ε admits a constant purchase of one offline.
Causality bounds every earlier purchase by c ε/n. -/
theorem ex_lower (hn : 0 < n) (he : 0 < ε) (he' : ε < 1)
    (h : Possible (ex_perturb hn he he') .cost c) :
    (n : ℝ) ≤ c * (1 + (n-1 : ℝ) * (ε / n)) := by
  let p := ex_perturb hn he he'
  let t := n-1
  have ht : t.succ = n := by unfold t; omega
  have ht' : (t : ℝ) + 1 = n := by rw [← Nat.cast_succ, ht]
  let d : Path := fun j => if j = t then p.B + 1 else 1
  let e : Path := fun _ => 1
  have heq : ∀ j, j < t → d j = 1 := by
    intro j hj
    simp [d, hj.ne]
  have heflat : Allowed p e := fun j hj => ⟨le_rfl, p.bounds j hj⟩
  have hd : Allowed p d := by
    intro j hj
    unfold d
    split
    · exact ⟨le_add_of_nonneg_left p.capacity, add_le_add_left (sub_le_self _ he.le) _⟩
    · exact heflat j hj
  have hB : 0 ≤ (n : ℝ) - ε := p.capacity
  have hoff : optimum p d ≤ 1 := by
    apply ex_upper (q := fun _ => 1) zero_le_one _ (fun _ _ => le_rfl)
    refine ⟨fun j => if j ≤ t then p.B else 0, ite_eq_left (Nat.zero_le _), ?_, ?_⟩
    · intro j _
      change 0 ≤ (if j ≤ t then p.B else 0) ∧ (if j ≤ t then p.B else 0) ≤ p.B
      split <;> simp [p.capacity]
    · intro j hj
      have hjt : j ≤ t := by change j < n at hj; omega
      rcases lt_or_eq_of_le hjt with hl | hlast
      · rw [heq j hl]
        simp [p, debit, ex_perturb, hjt, Nat.succ_le_of_lt hl, sub_nonneg.mp hB]
      · subst j
        have hneg : -p.B ≤ p.B := (neg_nonpos.mpr p.capacity).trans p.capacity
        simp only [d, ite_true, add_sub_cancel_right, debit, le_refl, zero_le_one]
        change True ∧ p.B ≤ p.B ∧
          (if t+1 ≤ t then p.B else 0) ≤ p.B - max (max p.B (1*p.B)) (-p.B)
        simp [max_eq_left hneg]
  obtain ⟨A, hc, hA, hw⟩ := h
  have hflat : peak (A e) n ≤ c * optimum p e := (hw e heflat).2
  rw [show optimum p e = ε / n from ex_flat hn he he'] at hflat
  have hpref : (∑ j ∈ Finset.range t, (1 - c * (ε / (n : ℝ)))) ≤
      ∑ j ∈ Finset.range t, (d j - A d j) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have heq' : ∀ k, k ≤ j → d k = e k := fun k hk => heq k (hk.trans_lt hj')
    rw [heq j hj', hA d e hd heflat j (by change j < n; omega) heq']
    exact sub_le_sub_left (((ex_peak_iff _ _ _).mp hflat).2 j (by omega)) _
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hpref
  have htotal : ∑ j ∈ Finset.range n, (d j - A d j) ≤ p.B := ex_balance (hw d hd).1
  rw [← ht, Finset.sum_range_succ, show d t = p.B + 1 by simp [d]] at htotal
  have hlast : peak (A d) n ≤ c * optimum p d := (hw d hd).2
  have hpay : A d t ≤ c :=
    (((ex_peak_iff _ _ _).mp hlast).2 t (by omega)).trans
      (mul_le_of_le_one_right (zero_le_one.trans hc) hoff)
  rw [show (n : ℝ) - 1 = t by linarith]
  linarith

/-- No smaller uniform factor works for peak minimization even if
every allowed input must have a strictly positive offline peak. -/
theorem ex_positive_sharp (hn : 0 < n) (hc : c < (n : ℝ)) :
    ∃ p : Box, p.n = n ∧
      (∀ i, p.r i = 1 ∧ p.charge i = p.B ∧ p.release i = p.B) ∧
      (∀ d, Allowed p d → 0 < optimum p d) ∧ ¬ Possible p .cost c := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let D := 2 * (n : ℝ) - c
  have hD : 0 < D := by unfold D; linarith
  let x := ((n : ℝ) - c) / D
  have hx : 0 < x := div_pos (sub_pos.mpr hc) hD
  have hx' : x < 1 := (div_lt_one hD).mpr (by unfold D; linarith)
  have hpos : 0 < x / (n : ℝ) := div_pos hx hn'
  refine ⟨ex_perturb hn hx hx', rfl, fun _ => ⟨rfl, rfl, rfl⟩,
    fun d hd => hpos.trans_le (ex_floor hn hx hx' d hd), ?_⟩
  intro hw
  have hc' : 0 ≤ c := zero_le_one.trans (Exists.choose_spec hw).1
  have hxD : D * x = (n : ℝ) - c := mul_div_cancel₀ _ hD.ne'
  have hfrac : ((n : ℝ)-1) * (x/n) ≤ x := by
    calc
      _ ≤ (n : ℝ) * (x/n) :=
        mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hpos.le
      _ = _ := mul_div_cancel₀ x hn'.ne'
  have hgap := mul_lt_mul_of_pos_right (show c < D by unfold D; linarith) hx
  linarith [mul_le_mul_of_nonneg_left hfrac hc', ex_lower hn hx hx' hw]

end Recharge.SharpPositive
