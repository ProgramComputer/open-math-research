import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Separation for finite families and passage to all lags

Minimize squared distance on the simplex of weights. A direct comparison
with a point on the segment to each vertex proves strict separation.
Normalization by the sum of absolute values keeps the limit nonzero.
-/

noncomputable section
namespace Threshold

private theorem simplex_compact (A : Type) [Fintype A] :
    IsCompact {w : A → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1} := by
  have hc : IsClosed {w : A → ℝ | ∀ a, 0 ≤ w a} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
  have hs : Continuous (fun w : A → ℝ => ∑ a, w a) :=
    continuous_finsetSum _ fun a _ => continuous_apply a
  refine (isCompact_Icc (a := (0 : A → ℝ)) (b := 1)).of_isClosed_subset
    (hc.inter (isClosed_eq hs continuous_const)) ?_
  rintro w ⟨hw, hw'⟩
  exact ⟨hw, fun a => (Finset.single_le_sum (fun b _ => hw b) (Finset.mem_univ a)).trans_eq hw'⟩

/-- If the inner product with the vertex is nonpositive, a specific point of the
segment to that vertex has smaller squared norm. -/
private theorem segment_decrease {B : Type} [Fintype B] (x y : B → ℝ)
    (hx : 0 < ∑ m, x m ^ 2) (hxy : ∑ m, x m * y m ≤ 0) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      (∑ m, ((1 - t) * x m + t * y m) ^ 2) < ∑ m, x m ^ 2 := by
  let a := ∑ m, x m ^ 2
  let b := ∑ m, y m ^ 2
  have hb : 0 ≤ b := Finset.sum_nonneg fun m _ => sq_nonneg _
  have hab : 0 < a + b := add_pos_of_pos_of_nonneg hx hb
  let t := a / (a + b)
  have ht : 0 < t := div_pos hx hab
  have ht' : t ≤ 1 := (div_le_one hab).mpr (le_add_of_nonneg_right hb)
  have he : t * (a + b) = a := div_mul_cancel₀ _ hab.ne'
  refine ⟨t, ht, ht', ?_⟩
  calc
    _ = (1 - t)^2 * a + t^2 * b + (2 * (1 - t) * t) * (∑ m, x m * y m) := by
      unfold a b
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (1 - t)^2 * a + t^2 * b :=
      add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr ht')) ht.le) hxy)
    _ = a - t * a := by
      calc
        _ = a - 2 * (t * a) + t * (t * (a + b)) := by ring
        _ = a - t * a := by rw [he]; ring
    _ < a := sub_lt_self _ (mul_pos ht hx)

/-- A normalized strict separator of finitely many vectors whose convex hull
does not contain zero. -/
theorem finite_separator {A B : Type} [Fintype A] [Fintype B] (a₀ : A)
    (v : A → B → ℝ)
    (h : ¬ ∃ w : A → ℝ, (∀ a, 0 ≤ w a) ∧ (∑ a, w a) = 1 ∧
      ∀ m, (∑ a, w a * v a m) = 0) :
    ∃ x : B → ℝ, (∑ m, |x m|) = 1 ∧ ∀ a, 0 < ∑ m, x m * v a m := by
  classical
  let z (w : A → ℝ) (m : B) := ∑ a, w a * v a m
  have hc : Continuous (fun w : A → ℝ => ∑ m, z w m ^ 2) :=
    continuous_finsetSum _ fun m _ =>
      (continuous_finsetSum _ fun a _ => (continuous_apply a).mul continuous_const).pow 2
  have hn : {w : A → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1}.Nonempty := by
    refine ⟨fun a => if a₀ = a then 1 else 0, ?_, ?_⟩
    · intro a
      by_cases ha : a₀ = a <;> simp [ha]
    · simp
  obtain ⟨w, hw, hmin⟩ := (simplex_compact A).exists_isMinOn hn hc.continuousOn
  have hz : ¬ ∀ m, z w m = 0 := fun hzero => h ⟨w, hw.1, hw.2, hzero⟩
  obtain ⟨m, hm⟩ := not_forall.mp hz
  have hpos : 0 < ∑ l, z w l ^ 2 :=
    (sq_pos_of_ne_zero hm).trans_le
      (Finset.single_le_sum (f := fun l => z w l ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ m))
  have hnorm : 0 < ∑ l, |z w l| :=
    (abs_pos.mpr hm).trans_le
      (Finset.single_le_sum (f := fun l => |z w l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ m))
  let d := ∑ l, |z w l|
  refine ⟨fun l => d⁻¹ * z w l, ?_, fun a => ?_⟩
  · simp only [d, abs_mul, abs_of_pos (inv_pos.mpr hnorm), ← Finset.mul_sum]
    exact inv_mul_cancel₀ hnorm.ne'
  simp only [mul_assoc, ← Finset.mul_sum]
  apply mul_pos (inv_pos.mpr hnorm)
  apply lt_of_not_ge
  intro hbad
  obtain ⟨t, ht, ht', hlt⟩ := segment_decrease (z w) (v a) hpos hbad
  let u (b : A) := (1 - t) * w b + if a = b then t else 0
  have hu : u ∈ {w : A → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1} := by
    constructor
    · intro b
      refine add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hw.1 b)) ?_
      split
      · exact ht.le
      · exact le_rfl
    · simp [u, Finset.sum_add_distrib, ← Finset.mul_sum, hw.2]
  have hzu (l : B) : z u l = (1 - t) * z w l + t * v a l := by
    simp [u, z, add_mul, Finset.sum_add_distrib, ite_mul, mul_assoc, ← Finset.mul_sum]
  apply hlt.not_ge
  simp_rw [← hzu]
  exact hmin hu

/-- Impose the first k weak inequalities on the same compact set of normalized
coefficients. Their intersection contains a vector that works for every lag. -/
theorem all_lags_separator {B : Type} [Fintype B] (s : ℕ) (v : ℕ → ℕ → B → ℝ)
    (h : ∀ k : ℕ, 1 ≤ k → ∃ x : B → ℝ, (∑ m, |x m|) = 1 ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j ≤ s → 0 < ∑ m, x m * v i j m) :
    ∃ x : B → ℝ, (∑ m, |x m|) = 1 ∧
      ∀ i : ℕ, 1 ≤ i → ∀ j : ℕ, j ≤ s → 0 ≤ ∑ m, x m * v i j m := by
  let S (k : ℕ) := {x : B → ℝ | (∑ m, |x m|) = 1 ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j ≤ s → 0 ≤ ∑ m, x m * v i j m}
  have hc (k : ℕ) : IsClosed (S k) := by
    have hn : Continuous (fun x : B → ℝ => ∑ m, |x m|) :=
      continuous_finsetSum _ fun m _ => (continuous_apply m).abs
    unfold S
    rw [Set.ofPred_and]
    refine (isClosed_eq hn continuous_const).inter ?_
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le continuous_const ?_
    exact continuous_finsetSum _ fun m _ => (continuous_apply m).mul continuous_const
  have h0 : IsCompact (S 0) := by
    refine (isCompact_Icc (a := (-1 : B → ℝ)) (b := 1)).of_isClosed_subset (hc 0) ?_
    intro x hx
    have hb (m : B) : |x m| ≤ 1 :=
      (Finset.single_le_sum (f := fun l => |x l|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ m)).trans_eq hx.1
    exact ⟨fun m => (abs_le.mp (hb m)).1, fun m => (abs_le.mp (hb m)).2⟩
  have hd (k : ℕ) : S (k+1) ⊆ S k :=
    fun _ hx => ⟨hx.1, fun i hi hik => hx.2 i hi (Nat.le_succ_of_le hik)⟩
  have hn (k : ℕ) : (S k).Nonempty := by
    obtain ⟨x, hx, hv⟩ := h (k+1) (Nat.succ_pos k)
    exact ⟨x, hx, fun i hi hik j hj => (hv i hi (Nat.le_succ_of_le hik) j hj).le⟩
  obtain ⟨x, hx⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hd hn h0 hc
  have hx' := Set.mem_iInter.mp hx
  exact ⟨x, (hx' 0).1, fun i hi => (hx' i).2 i hi le_rfl⟩

end Threshold
