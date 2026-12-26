import RRandom
import RBalance

/-!
# Derandomization for both peak objectives

For each interval, choose the affine debit branch active at the mean
purchase in each slot. The sum of the chosen affine functions lies below
the sampled draw on that interval. Its expectation equals the draw at
the mean purchases. Hence the mean purchases pass every interval test.

This proof uses only the integrability of purchases and their peak.
It does not select or average any random storage-level witness.
-/

noncomputable section
namespace Recharge

namespace Mean
variable {Ω : Type} {M : Mean Ω}
variable {X Y : Ω → ℝ} {a b : ℝ}

/-- The random quantity X admits an integrable lower bound of mean a. -/
private def Supports (M : Mean Ω) (X : Ω → ℝ) (a : ℝ) : Prop :=
  ∃ Z, M.integrable Z ∧ M.expect Z = a ∧ ∀ w, Z w ≤ X w

private lemma self_support (h : M.integrable X) :
    M.Supports X (M.expect X) := ⟨X,h,rfl,fun _ => le_rfl⟩

private lemma const_support (M : Mean Ω) (a : ℝ) :
    M.Supports (fun _ => a) a :=
  ⟨fun _ => a,(M.const a).1,(M.const a).2,fun _ => le_rfl⟩

private lemma Supports.upper (h : M.Supports X a) (hb : ∀ w, X w ≤ b) : a ≤ b := by
  obtain ⟨Z,hZ,he,hZX⟩ := h
  have hh := M.mono hZ (M.const b).1 (fun w => (hZX w).trans (hb w))
  rw [he,(M.const b).2] at hh
  exact hh

private lemma Supports.add (hx : M.Supports X a) (hy : M.Supports Y b) :
    M.Supports (fun w => X w + Y w) (a+b) := by
  obtain ⟨U,hU,rfl,hUX⟩ := hx
  obtain ⟨V,hV,rfl,hVY⟩ := hy
  exact ⟨_,(M.add hU hV).1,(M.add hU hV).2,fun w => add_le_add (hUX w) (hVY w)⟩

/-- Select the larger mean and keep the corresponding lower bound. -/
private lemma Supports.max (hx : M.Supports X a) (hy : M.Supports Y b) :
    M.Supports (fun w => max (X w) (Y w)) (max a b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h]
    obtain ⟨Z,hZ,he,hZY⟩ := hy
    exact ⟨Z,hZ,he,fun w => (hZY w).trans (le_max_right _ _)⟩
  · rw [max_eq_left h]
    obtain ⟨Z,hZ,he,hZX⟩ := hx
    exact ⟨Z,hZ,he,fun w => (hZX w).trans (le_max_left _ _)⟩

private lemma difference (x : ℝ) (h : M.integrable X) :
    M.integrable (fun w => x - X w) ∧
      M.expect (fun w => x - X w) = x - M.expect X := by
  have hneg := M.scale (-1) h
  have hh := M.add (M.const x).1 hneg.1
  rw [(M.const x).2,hneg.2] at hh
  simpa only [neg_one_mul,sub_eq_add_neg] using hh

private lemma debit_support (p : Box) (i : ℕ) (h : M.integrable X) :
    M.Supports (fun w => debit p i (X w)) (debit p i (M.expect X)) := by
  have hs := M.scale (p.r i) h
  have hscaled := self_support hs.1
  rw [hs.2] at hscaled
  exact ((self_support h).max hscaled).max (M.const_support _)

end Mean

namespace Lottery
variable {p : Box} {d : Path} {L : Lottery}

private lemma draw_support (h : L.Valid p d) (s t : ℕ) (ht : t ≤ p.n) :
    L.law.Supports (fun w => draw p (fun i => d i - L.buy w i) s t)
      (draw p (fun i => d i - L.average i) s t) := by
  induction t with
  | zero => exact L.law.const_support 0
  | succ t ih =>
    by_cases hs : s ≤ t
    · simp only [draw_succ _ _ hs]
      have hx := Mean.difference (d t) (h.2.1 t ht)
      have ha := Mean.debit_support p t hx.1
      rw [hx.2] at ha
      exact (ih (Nat.le_of_succ_le ht)).add ha
    · simp only [draw_empty _ _ (show t+1 ≤ s by omega)]
      exact L.law.const_support 0

/-- The mean actions satisfy every rate and interval constraint. -/
theorem average_feasible (h : L.Valid p d) : Feasible p d L.average := by
  apply from_intervals
  · intro i hi
    have hh := L.law.mono (L.law.const 0).1 (h.2.1 i hi)
      (fun w => (slot_limits (h.1 w) hi).1)
    rw [(L.law.const 0).2] at hh
    exact hh
  · intro i hi
    have hx := Mean.difference (d i) (h.2.1 i hi)
    have ha := Mean.self_support hx.1
    rw [hx.2] at ha
    exact ha.upper fun w => (slot_limits (h.1 w) hi).2.1
  · intro s t hs ht
    exact (draw_support h s t ht).upper fun w => draw_bound (h.1 w) hs ht

theorem average_peak_le (h : L.Valid p d) :
    peak L.average p.n ≤ L.expectedPeak p.n := by
  refine peak_le.mpr ⟨?_,fun i hi => ?_⟩
  · have hh := L.law.mono (L.law.const 0).1 h.2.2 (fun w => peak_nn (L.buy w) p.n)
    rw [(L.law.const 0).2] at hh
    exact hh
  · exact L.law.mono (h.2.1 i hi) h.2.2 (fun w => peak_at (L.buy w) hi)

/-- A deterministic purchase sequence as a point distribution. -/
def certain (q : Path) : Lottery where
  Ω := Unit
  law := {
    integrable := fun _ => True
    expect := fun X => X ()
    const := fun _ => ⟨trivial,rfl⟩
    add := fun _ _ => ⟨trivial,rfl⟩
    scale := fun _ {_} _ => ⟨trivial,rfl⟩
    mono := fun _ _ h => h () }
  buy := fun _ => q

end Lottery

variable {p : Box} {d : Path} {g : Goal} {c : ℝ}

private lemma average_performs {A : Path → Lottery} (hc : 1 ≤ c)
    (h : RandomPerforms p g c A d) : Performs p g c (fun e => (A e).average) d := by
  obtain ⟨hv,hb⟩ := h
  refine ⟨Lottery.average_feasible hv, ?_⟩
  have hm := Lottery.average_peak_le hv
  cases g with
  | cost => exact hm.trans hb
  | saving =>
    exact le_trans hb (mul_le_mul_of_nonneg_left (sub_le_sub_left hm _) (zero_le_one.trans hc))

private lemma certain_performs {A : Path → Path} (h : Performs p g c A d) :
    RandomPerforms p g c (fun e => Lottery.certain (A e)) d :=
  ⟨⟨fun _ => h.1,fun _ _ => trivial,trivial⟩,h.2⟩

theorem random_possible_iff (p : Box) (g : Goal) (c : ℝ) :
    RandomPossible p g c ↔ Possible p g c := by
  constructor
  · rintro ⟨A,hc,ha,hw⟩
    exact ⟨fun d => (A d).average,hc,ha,fun d hd => average_performs hc (hw d hd)⟩
  · rintro ⟨A,hc,ha,hw⟩
    exact ⟨fun d => Lottery.certain (A d),hc,ha,fun d hd => certain_performs (hw d hd)⟩

theorem random_chain_iff (p : Box) (g : Goal) (d : Path) (c : ℝ) :
    RandomChain p g d c ↔ Chain p g d c := by
  constructor
  · rintro ⟨hc,A,ha,hw⟩
    exact ⟨hc,fun e => (A e).average,ha,fun i hi => average_performs hc (hw i hi)⟩
  · rintro ⟨hc,A,ha,hw⟩
    exact ⟨hc,fun e => Lottery.certain (A e),ha,fun i hi => certain_performs (hw i hi)⟩

/-- Randomization cannot improve either objective measured by expected
peak on each fixed demand input, even when only mean actions are causal. -/
theorem random_comparison : RandomComparison :=
  ⟨fun _ _ _ h => ⟨Lottery.average_feasible h, Lottery.average_peak_le h⟩,
    fun p g c => ⟨random_possible_iff p g c, fun d => random_chain_iff p g d c⟩⟩

#print axioms random_comparison

end Recharge
