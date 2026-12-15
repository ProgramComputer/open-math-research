import RmSignal

noncomputable section
namespace Reuse
open scoped Classical
variable {R V T : Type} [Fintype R] [Fintype V] [LinearOrder V] [Fintype T]
variable {D : RankKit R} {c : V → ℝ} {z : V → T → ℝ} {A : (V → R) → V → T → ℝ}

namespace RankKit
variable (D : RankKit R)
-- A function constant off the atom at zero can be weighted by the full first moment.
theorem tilt (h : R → ℝ) (hb : ∀ i, 0 ≤ h i)
    (hs : ∀ i j, 1 ≤ D.g i → 1 ≤ D.g j → h i = h j) :
    D.meanG * (∑ j, D.p j * ((1 - D.zeroRank j) * h j)) ≤
    ∑ i, D.p i * (D.g i * h i) := by
  unfold meanG
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (D.pnonneg _)
  rcases D.atoms i with hi|hi
  · simp [hi]
  apply mul_le_mul_of_nonneg_left _ (D.gnn i)
  calc
    _ ≤ ∑ j, D.p j * h i := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (D.pnonneg _)
      rcases D.atoms j with hj|hj
      · simpa [zeroRank,hj] using hb i
      · have hz : D.g j ≠ 0 := by linarith
        simp [zeroRank,hz,hs j i hj hi]
    _ = h i := by rw [← Finset.sum_mul,D.norm,one_mul]

theorem two_low (u v : V) (h : u ≠ v) :
    D.av (fun r : V → R => D.zeroRank (r v) * D.zeroRank (r u)) = 1/400 := by
  have el : ∑ i, D.p i * D.zeroRank i = 1/20 := by simpa [zeroRank,mul_ite] using D.low
  rw [D.av_resample v]
  simp only [Function.update_self, Function.update_of_ne h, ← mul_assoc,
    ← Finset.sum_mul,el]
  rw [D.av_mul,D.av_zeroRank]
  norm_num

theorem mean_lb : 10000 ≤ D.meanG := D.mean
theorem mean_nn : 0 ≤ D.meanG := by linarith [D.mean_lb]
end RankKit
namespace Profile
variable (H : Profile D c z A)
include H

theorem part_cond {u v : V} {t : T} (hp : 0 < D.part c A u t v) :
    u ≠ v ∧ c v * (1 - D.eps) < c u ∧ c u / 2 ≤ c v := by
  have ex : ∃ r, 0 < D.sel c A r u t v := by
    by_contra! hn
    have h := D.av_mono (f := fun r => D.sel c A r u t v) (h := fun _ => 0) hn
    rw [D.av_const] at h
    exact hp.not_ge h
  obtain ⟨r,hr⟩ := ex
  unfold RankKit.sel RankKit.hit at hr
  split at hr
  next sel =>
    split at hr
    next h =>
      refine ⟨fun e => D.irref c r v (e ▸ h), sel.2, ?_⟩
      exact (D.pr_ge c (H.cn u) r).trans ((D.pr_ord c h).trans (D.pr_le c (H.cn v) r))
    · exact (lt_irrefl _ hr).elim
  · exact (lt_irrefl _ hr).elim

theorem sig_nn (u : V) (t : T) (r : V → R) : 0 ≤ D.signal c A u t r :=
  mul_nonneg (D.zeronn _) (H.alive_nn _ _ _)

theorem sig_le (u : V) (t : T) (r : V → R) : D.signal c A u t r ≤ D.zeroRank (r u) :=
  mul_le_of_le_one_right (D.zeronn _) (H.alive_le _ _ _)

theorem below {u v : V} (hd : c v * (1 - D.eps) < c u) (r : V → R)
    (h : 1 ≤ D.g (r v)) (e : D.g (r u) = 0) : D.price c r v < D.price c r u := by
  rw [D.pr_zero c e]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (le_mul_of_one_le_right D.eps_pos.le h) 1) (H.cn v)) hd

theorem sig_eq {u v : V} {t : T} (hp : 0 < D.part c A u t v) (r s : V → R)
    (common : ∀ w, w ≠ v → r w = s w) (hr : 1 ≤ D.g (r v)) (hs : 1 ≤ D.g (s v)) :
    D.signal c A u t r = D.signal c A u t s := by
  obtain ⟨ne,hd,_⟩ := H.part_cond hp
  have eu := common u ne
  unfold RankKit.signal
  rw [eu]
  by_cases h : D.g (s u) = 0
  · have lr := H.below hd r hr (eu.symm ▸ h)
    have ls := H.below hd s hs h
    congr 1
    unfold RankKit.alive RankKit.pre
    congr 1
    apply Fintype.sum_congr
    intro w
    by_cases hw : w = v
    · subst w
      have nr : ¬ D.before c r v u := fun a => lr.not_ge (D.pr_ord c a)
      have ns : ¬ D.before c s v u := fun a => ls.not_ge (D.pr_ord c a)
      simp [nr,ns]
    · have eq : D.before c r w u ↔ D.before c s w u := by
        unfold RankKit.before
        rw [D.pr_same c eu,D.pr_same c (common w hw)]
      rw [eq]
      split
      next b =>
        exact H.stable v r s w t common (Or.inl (lr.trans_le (D.pr_ord c (eq.mpr b))))
          (Or.inl (ls.trans_le (D.pr_ord c b)))
      · rfl
  · simp [RankKit.zeroRank,h]

theorem signal_moment {u v : V} {t : T} (hp : 0 < D.part c A u t v) :
    D.meanG * ((D.mass c A u t - 1/20) / 20) ≤
      D.av (fun r => D.g (r v) * D.signal c A u t r) := by
  let f := D.signal c A u t
  let k (r : V → R) := (1 - D.zeroRank (r v)) * f r
  have h : D.av f - 1/400 ≤ D.av k := by
    rw [← D.two_low u v (H.part_cond hp).1, ← D.av_sub]
    refine D.av_mono fun r => ?_
    unfold k
    rw [sub_mul,one_mul]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (H.sig_le _ _ _) (D.zeronn _)) _
  have e : (D.mass c A u t - 1/20) / 20 ≤ D.av k := by
    have he : D.mass c A u t / 20 ≤ D.av f := H.signal_lower u t
    linarith
  refine (mul_le_mul_of_nonneg_left e D.mean_nn).trans ?_
  rw [D.av_resample v k, ← D.av_mul, D.av_resample v (fun r => D.g (r v) * D.signal c A u t r)]
  refine D.av_mono fun r => ?_
  simp only [k, Function.update_self]
  refine D.tilt (fun i => f (Function.update r v i)) (fun i => H.sig_nn _ _ _) ?_
  intro i j hi hj
  apply H.sig_eq hp
  · intro w hw
    simp [Function.update_of_ne hw]
  · simpa using hi
  · simpa using hj
end Profile
end Reuse
