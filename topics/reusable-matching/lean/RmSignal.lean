import RmCapture

noncomputable section
namespace Reuse
open scoped Classical
variable {R V T : Type} [Fintype R] [Fintype V] [LinearOrder V] [Fintype T]
variable {D : RankKit R} {c : V → ℝ} {z : V → T → ℝ} {A : (V → R) → V → T → ℝ}

namespace RankKit
variable (D : RankKit R) (c : V → ℝ) (A : (V → R) → V → T → ℝ)

def alive (r : V → R) (u : V) (t : T) := 1 - D.pre c A r u t
def signal (u : V) (t : T) (r : V → R) := D.zeroRank (r u) * D.alive c A r u t
def meanG := ∑ i, D.p i * D.g i

omit [Fintype V] [LinearOrder V] in
theorem pr_le {v : V} (hv : 0 ≤ c v) (r : V → R) : D.price c r v ≤ c v := by
  have he := mul_nonneg D.eps_pos.le (D.gnn (r v))
  unfold price
  nlinarith only [mul_nonneg hv he]

omit [Fintype V] [LinearOrder V] in
theorem pr_ge {v : V} (hv : 0 ≤ c v) (r : V → R) : c v / 2 ≤ D.price c r v := by
  have he := (mul_le_mul_of_nonneg_left (D.upper (r v)) D.eps_pos.le).trans D.epsK
  unfold price
  linarith [mul_le_mul_of_nonneg_left he hv]

omit [Fintype V] in
theorem pr_ord {u v : V} {r : V → R} (h : D.before c r v u) :
    D.price c r u ≤ D.price c r v := h.elim (fun a => a.le) (fun a => a.1.ge)

omit [Fintype V] [LinearOrder V] in
theorem pr_zero {u : V} {r : V → R} (h : D.g (r u) = 0) : D.price c r u = c u := by
  simp [price,h]

omit [Fintype V] [LinearOrder V] in
theorem pr_same {u : V} {r s : V → R} (h : r u = s u) :
    D.price c r u = D.price c s u := by simp [price,h]
end RankKit
namespace Profile
variable (H : Profile D c z A)
include H
theorem hit_nn (r : V → R) (u : V) (t : T) (v : V) : 0 ≤ D.hit c A r u t v := by
  unfold RankKit.hit
  split
  · apply H.an
  · exact le_rfl

theorem hit_le (r : V → R) (u : V) (t : T) (v : V) : D.hit c A r u t v ≤ A r v t := by
  unfold RankKit.hit
  split
  · exact le_rfl
  · apply H.an

theorem alive_nn (r : V → R) (u : V) (t : T) : 0 ≤ D.alive c A r u t := by
  apply sub_nonneg.mpr
  exact le_trans (Finset.sum_le_sum (fun v _ => H.hit_le r u t v)) (H.asum r t)

theorem alive_le (r : V → R) (u : V) (t : T) : D.alive c A r u t ≤ 1 :=
  sub_le_self _ (Finset.sum_nonneg fun v _ => H.hit_nn r u t v)

theorem sel_nn (r : V → R) (u : V) (t : T) (v : V) : 0 ≤ D.sel c A r u t v := by
  unfold RankKit.sel
  split
  · apply H.hit_nn
  · exact le_rfl

theorem sel_le (r : V → R) (u : V) (t : T) (v : V) : D.sel c A r u t v ≤ A r v t := by
  unfold RankKit.sel
  split
  · apply H.hit_le
  · apply H.an

theorem part_nn (u : V) (t : T) (v : V) : 0 ≤ D.part c A u t v :=
  D.av_nonneg fun r => H.sel_nn r u t v

theorem mass_le (u : V) (t : T) : D.mass c A u t ≤ 1 := by
  unfold RankKit.mass RankKit.part
  rw [← D.av_sum (fun r v => D.sel c A r u t v), ← D.av_const (V:=V) 1]
  exact D.av_mono fun r => (Finset.sum_le_sum fun v _ => H.sel_le r u t v).trans (H.asum r t)

/-- A chosen slot survives every strict predecessor when its owner has zero discount. -/
theorem promote (u : V) (t : T) {r s : V → R} (h : ∀ w, w ≠ u → r w = s w)
    (hz : D.g (s u) = 0) :
    ∑ v, D.sel c A r u t v ≤ D.alive c A s u t := by
  apply le_sub_iff_add_le.mpr
  unfold RankKit.pre
  rw [← Finset.sum_add_distrib]
  refine le_trans (Finset.sum_le_sum fun v _ => ?_) (H.asum r t)
  by_cases hv : D.before c s v u
  · have ne : v ≠ u := fun e => D.irref c s u (e ▸ hv)
    have eq := D.pr_same c (h v ne)
    have high : c u ≤ D.price c r v := by
      rw [eq, ← D.pr_zero c hz]
      exact D.pr_ord c hv
    have old : D.before c r v u := by
      rcases (D.pr_le c (H.cn u) r).lt_or_eq with hl|he
      · exact Or.inl (lt_of_lt_of_le hl high)
      · unfold RankKit.before at *
        rw [he, eq, ← D.pr_zero c hz]
        exact hv
    rw [ite_eq_left hv, H.stable u r s v t h old hv]
    simp [RankKit.sel, not_lt.mpr high]
  · rw [ite_eq_right hv, add_zero]
    exact H.sel_le r u t v

theorem signal_lower (u : V) (t : T) :
    D.mass c A u t / 20 ≤ D.av (D.signal c A u t) := by
  let f (r : V → R) := ∑ v, D.sel c A r u t v
  have ef : D.mass c A u t = D.av f := (D.av_sum (fun r v => D.sel c A r u t v)).symm
  have low : ∑ i, D.p i * D.zeroRank i = 1/20 := by simpa [RankKit.zeroRank,mul_ite] using D.low
  rw [ef, div_eq_mul_one_div, D.av_resample u f, ← D.av_mul', D.av_resample u (D.signal c A u t)]
  refine D.av_mono fun r => ?_
  let m := ∑ j, D.p j * f (Function.update r u j)
  change m * (1/20) ≤ _
  rw [← low, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm, RankKit.signal, Function.update_self, mul_comm m]
  refine mul_le_mul_of_nonneg_left ?_ (D.pnonneg i)
  by_cases h : D.g i = 0
  · simp only [RankKit.zeroRank,h, ite_true, one_mul]
    have e : m ≤ (∑ j, D.p j) * D.alive c A (Function.update r u i) u t := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (D.pnonneg j)
      apply H.promote u t
      · intro w hw
        simp [Function.update_of_ne hw]
      · simpa using h
    simpa [D.norm] using e
  · simp [RankKit.zeroRank,h]
end Profile
end Reuse
