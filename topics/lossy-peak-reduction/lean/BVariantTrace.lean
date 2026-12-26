import BVariants
import BResolution

/-! A finite trace certificate for the alternative rules. The induction
below compares it to the recursive algorithm at every slot, for either
export convention. -/

noncomputable section
namespace Shaving.Variant

variable {v : Variant} {p : Data} {a : Rule}
  {q b g e : ℕ → ℝ} {s : ℕ → ℕ} {R : ℝ}

def Comparator (p : Data) (q b : ℕ → ℝ) (R : ℝ) : Prop :=
  R < p.D ∧ b 0 = p.B ∧
  (∀ i, i ≤ p.n → 0 ≤ b i ∧ b i ≤ p.B) ∧
  ∀ i, i < p.n → 0 < p.d i ∧ 0 ≤ q i ∧ q i ≤ p.d i ∧ q i ≤ R ∧
    b (i+1) = b i - (p.d i - q i)

lemma Comparator.feasible (h : Comparator p q b R) (z : Bool) :
    Feasible p z q b := by
  refine ⟨h.2.1, h.2.2.1, ?_⟩
  intro i hi
  obtain ⟨_, hq, hb, _, step⟩ := h.2.2.2 i hi
  have eff : p.r i * (p.d i - q i) ≤ p.d i - q i :=
    mul_le_of_le_one_left (sub_nonneg.mpr hb) (p.eff i hi).2
  exact ⟨fun _ => hq, by rw [step, debit, max_eq_left eff]⟩

/-- The candidate requests g, start levels e, and full indices s must
verify the rule, storage balance and timestamp update in every slot. -/
def Trace (v : Variant) (p : Data) (a : Rule)
    (g e : ℕ → ℝ) (s : ℕ → ℕ) : Prop :=
  e 0 = p.B ∧ s 0 = 0 ∧
  (∀ i, i ≤ p.n → 0 ≤ e i ∧ e i ≤ p.B) ∧
  ∀ i, i < p.n →
    (0 ≤ g i ∧ g i ≤ p.D) ∧
    request v p a false i (e i) (s i) = g i ∧
    e (i+1) = min p.B (e i - debit (p.r i) (p.d i - g i)) ∧
    s (i+1) = match v with
      | .gross => if e (i+1) = p.B then i+1 else s i
      | .earlier => if e i = p.B then i else s i

private lemma Trace.request_eq (h : Trace v p a g e s) (z : Bool) {i : ℕ} (hi : i < p.n) :
    request v p a z i (e i) (s i) = g i := by
  have row := h.2.2.2 i hi
  change floorAt z (request v p a false i (e i) (s i)) = _
  rw [row.2.1]
  cases z
  · rfl
  · exact max_eq_right row.1.1

lemma Trace.run_eq (h : Trace v p a g e s) (z : Bool) {i : ℕ} (hi : i ≤ p.n) :
    run v p a z i = (e i, s i) := by
  induction i with
  | zero => rw [run, h.1, h.2.1]
  | succ i ih =>
    rw [run, ih (Nat.le_of_succ_le hi)]
    have row := h.2.2.2 i hi
    dsimp only
    rw [h.request_eq z hi, ← row.2.2.1, row.2.2.2]
    cases v <;> rfl

lemma Trace.buy_eq (h : Trace v p a g e s) (z : Bool) {i : ℕ} (hi : i < p.n) :
    purchase v p a z i = g i := by
  rw [purchase, h.run_eq z hi.le]
  exact h.request_eq z hi

lemma Trace.feasible (h : Trace v p a g e s) (z : Bool) :
    Feasible p z (purchase v p a z) (fun i => (run v p a z i).1) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi
    dsimp only
    rw [h.run_eq z hi]
    exact h.2.2.1 i hi
  · intro i hi
    dsimp only
    rw [h.buy_eq z hi, h.run_eq z hi.le, h.run_eq z hi]
    have row := h.2.2.2 i hi
    exact ⟨fun _ => row.1.1, row.2.2.1.trans_le (min_le_right _ _)⟩

theorem failure_of_trace (off : Comparator p q b R) (on : Trace v p a g e s)
    (hn : 0 < p.n) (last : g (p.n - 1) = p.D) : Failure v p a q b R := by
  refine ⟨off.1, off.2.2.2, ?_⟩
  intro z
  have peak : purchase v p a z (p.n - 1) = p.D :=
    (on.buy_eq z (by omega)).trans last
  refine ⟨off.feasible z, on.feasible z, ?_, peak, ?_⟩
  · intro i hi
    rw [on.buy_eq z hi]
    exact (on.2.2.2 i hi).1
  · intro C
    rw [peak, sub_self, mul_zero]
    exact sub_pos.mpr off.1

end Shaving.Variant
