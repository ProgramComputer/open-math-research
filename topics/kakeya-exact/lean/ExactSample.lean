import ExactBase
import ExactQuestion

noncomputable section
namespace ExactGauge

/-- A unit segment of slope in [0,1] has horizontal span at least one half. -/
private lemma sampleSpan (s : Set Pt) (hs : Kakeya s) (m : ℝ) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    ∃ q : Pt, ∀ x ∈ Set.Icc (0 : ℝ) (1/2), (q.1 + x, q.2 + m*x) ∈ s := by
  let d := Real.sqrt (1 + m^2)
  have hd : 0 < d := by unfold d; positivity
  have hd2 : d^2 = 1 + m^2 := Real.sq_sqrt (by positivity)
  have hu : (1/d)^2 + (m/d)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, div_eq_iff (by positivity)]
    rw [hd2]
    ring
  have hd' : d ≤ 2 := by
    nlinarith [hm.2, mul_le_mul_of_nonneg_left hm.2 hm.1]
  obtain ⟨q, hq⟩ := hs.2 _ _ hu
  refine ⟨q, ?_⟩
  rintro x ⟨hx, hx'⟩
  have hxd : x*d ≤ 1 :=
    (mul_le_mul hx' hd' hd.le (by norm_num)).trans (by norm_num)
  have h := hq (x*d) ⟨mul_nonneg hx hd.le, hxd⟩
  rw [show x*d*(1/d) = x by field_simp, show x*d*(m/d) = m*x by field_simp] at h
  exact h

theorem sample (s : Set Pt) (hs : Kakeya s) (N : ℕ) (hn : 0 < N) :
    ∃ p : Samples N → Pt, Racing N p ∧ ∀ x, p x ∈ s := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  let m (j : Fin N) := (j.val : ℝ)/N
  let dx (i : Fin N) := (i.val : ℝ)/(2*N)
  have hm (j : Fin N) : m j ∈ Set.Icc (0 : ℝ) 1 := by
    unfold m
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hN, one_mul]
    exact_mod_cast j.isLt.le
  obtain ⟨q, hq⟩ := Classical.axiomOfChoice (fun j => sampleSpan s hs (m j) (hm j))
  refine ⟨fun x => ((q x.1).1 + dx x.2, (q x.1).2 + m x.1 * dx x.2), ?_, ?_⟩
  · intro j
    refine ⟨(q j).1, (q j).2 - m j * (q j).1, fun i => ⟨rfl, ?_⟩⟩
    dsimp [m, dx]
    ring
  · rintro ⟨j, i⟩
    apply hq j (dx i)
    unfold dx
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity : 0 < 2*(N:ℝ)), show (1/2:ℝ)*(2*N) = N by ring]
    exact_mod_cast i.isLt.le

end ExactGauge
